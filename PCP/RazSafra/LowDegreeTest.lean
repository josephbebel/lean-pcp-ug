import PCP.RazSafra.Theorem10Concrete
import PCP.RazSafra.Lemma4.LowDegreeReconstruction
import PCP.RazSafra.Lemma4.TightReconstruction
import PCP.ALMSS.PlaneConsistency
import Probability.Events.Averaging
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finiteness

/-!
# Raz–Safra 1997: the plane-vs-plane low-degree test

This file states the plane-vs-plane low-degree test of Raz and Safra (RS97) and its `d = 3`
analysis from §§2–5 of the paper: the paper's line and plane sets `S₁`, `S₂`,
low-degree encodings and plane tables, the plane-pair sampler and consistency graph, the
incidence counts of Claim 3, the stack geometry used by Lemma 4, the `[T,e]` extensions and
small-label estimates of the limited-pluralism Theorem 9, and the line-point test in the strong
form of Arora–Lund–Motwani–Sudan–Szegedy (ALMSS). Other modules of `PCP.RazSafra` contain the
reusable algebra, incidence, graph and interpolation lemmas.

Lemma 4 interpolation at the paper's literal `alphaPlus` threshold remains open in this
development. The form with threshold `(2*r+1)/|F|` is proved in
`PCP.RazSafra.Lemma4.DirectionDensity`.

The `d = 3` Theorem 10/9/8 statements are proved in `PCP.RazSafra.Theorem10Strong`, using the
`(2*r+1)/|F|` form of Lemma 4.

## References

* R. Raz and S. Safra, *A sub-constant error-probability low-degree test, and a sub-constant
  error-probability PCP characterization of NP* (RS97).
* I. Dinur, E. Fischer, G. Kindler, R. Raz and S. Safra, *PCP characterizations of NP: towards a
  polynomially-small error-probability*, cited here as Ppcp49 (formalized in `PCP.DFKRS`).
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Paper objects -/

noncomputable instance AffPlane.instDecidablePredDirSpan {d : ℕ} (p : AffPlane F d) :
    DecidablePred (fun v : Fin d → F => v ∈ p.dirSpan) :=
  Classical.decPred _

/-- `AffLine F d` is equivalent to the product of base and direction vectors. -/
def AffLine.equivProd (F : Type*) (d : ℕ) :
    AffLine F d ≃ ((Fin d → F) × (Fin d → F)) where
  toFun ℓ := (ℓ.base, ℓ.dir)
  invFun t := ⟨t.1, t.2⟩
  left_inv := by intro ℓ; cases ℓ; rfl
  right_inv := by intro t; rfl

instance instFintypeAffLine {F : Type*} [Fintype F] (d : ℕ) :
    Fintype (AffLine F d) :=
  Fintype.ofEquiv _ (AffLine.equivProd F d).symm

instance instDecidableEqAffLine {F : Type*} [DecidableEq F] (d : ℕ) :
    DecidableEq (AffLine F d) :=
  fun _ _ => decidable_of_iff _ (AffLine.equivProd F d).injective.eq_iff

/-! ### Genuine paper lines -/

/--
The paper's line set `S₁`: genuine affine lines, represented by nondegenerate
affine-line charts.

The ambient `AffLine` type is a lightweight chart type.  Intersection statements about the
paper's lines use this subtype so that a "line" has exactly `|F|` points, as in RS97.
-/
abbrev RS97Line (F : Type*) [Field F] (d : ℕ) :=
  {ℓ : AffLine F d // ℓ.Nondegenerate}

namespace RS97Line

instance instCoe {d : ℕ} : Coe (RS97Line F d) (AffLine F d) :=
  ⟨Subtype.val⟩

noncomputable instance instFintype {d : ℕ} : Fintype (RS97Line F d) := by
  classical
  unfold RS97Line
  infer_instance

/-- The standard coordinate line `span(e₀)` in `F³`. -/
def coordinateLine3 (F : Type*) [Field F] : RS97Line F 3 :=
  ⟨{ base := fun _ => 0
     dir := fun i => if i = 0 then 1 else 0 }, by
    exact ⟨0, by simp⟩⟩

instance instNonemptyDim3 : Nonempty (RS97Line F 3) :=
  ⟨coordinateLine3 F⟩

omit [Fintype F] [DecidableEq F] in
/-- A genuine paper line has injective affine coordinates. -/
theorem pointAt_injective {d : ℕ} (ℓ : RS97Line F d) :
    Function.Injective (ℓ : AffLine F d).pointAt :=
  (ℓ : AffLine F d).pointAt_injective_of_nondegenerate ℓ.property

omit [DecidableEq F] in
/-- A genuine paper line contains exactly `|F|` points. -/
theorem points_card {d : ℕ} [DecidableEq (Fin d → F)] (ℓ : RS97Line F d) :
    (ℓ : AffLine F d).points.card = Fintype.card F :=
  (ℓ : AffLine F d).points_card_eq_of_nondegenerate ℓ.property

end RS97Line

/-! ### Geometric paper lines as point sets -/

/--
The paper's `S₁` itself: genuine affine lines as point sets.  The chart subtype
`RS97Line` is useful internally, but the paper sampler ranges over geometric
lines, not duplicate nondegenerate parameterizations.
-/
abbrev RS97LineSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :=
  {S : Finset (Fin d → F) // ∃ ℓ : RS97Line F d, (ℓ : AffLine F d).points = S}

namespace RS97LineSet

noncomputable instance instFintype {d : ℕ} : Fintype (RS97LineSet F d) := by
  classical
  unfold RS97LineSet
  infer_instance

instance instDecidableEq {d : ℕ} : DecidableEq (RS97LineSet F d) := by
  classical
  infer_instance

/-- A chosen nondegenerate chart for a geometric paper line. -/
noncomputable def chart {d : ℕ} (L : RS97LineSet F d) : RS97Line F d :=
  Classical.choose L.property

theorem chart_points {d : ℕ} (L : RS97LineSet F d) :
    (L.chart : AffLine F d).points = L.1 :=
  Classical.choose_spec L.property

end RS97LineSet

/-- RS97 low-degree encodings: total-degree-`≤ r` polynomials on `F^d`. -/
abbrev RS97Encoding (F : Type*) [Field F] (d r : ℕ) : Type _ :=
  { g : MvPolynomial (Fin d) F // g.totalDegree ≤ r }

/-- The finite module of total-degree-`≤ r` multivariate polynomials on `F^d`. -/
abbrev DegreeBoundedMvPoly (F : Type*) [Field F] (d r : ℕ) : Type _ :=
  ↥(MvPolynomial.restrictTotalDegree (Fin d) F r)

instance instFiniteDegreeBoundedMvPoly {F : Type*} [Field F] [Fintype F] (d r : ℕ) :
    Finite (DegreeBoundedMvPoly F d r) :=
  Module.finite_of_finite F

noncomputable instance instFintypeDegreeBoundedMvPoly
    {F : Type*} [Field F] [Fintype F] (d r : ℕ) :
    Fintype (DegreeBoundedMvPoly F d r) :=
  Fintype.ofFinite _

/-- `RS97Encoding` is equivalent to the finite total-degree-bounded module. -/
def RS97Encoding.equivDegreeBoundedMvPoly {F : Type*} [Field F] (d r : ℕ) :
    RS97Encoding F d r ≃ DegreeBoundedMvPoly F d r where
  toFun g := ⟨(g : MvPolynomial (Fin d) F),
    (MvPolynomial.mem_restrictTotalDegree (Fin d) r
      (g : MvPolynomial (Fin d) F)).mpr g.property⟩
  invFun g := ⟨(g : MvPolynomial (Fin d) F),
    (MvPolynomial.mem_restrictTotalDegree (Fin d) r
      (g : MvPolynomial (Fin d) F)).mp g.property⟩
  left_inv := by
    intro g
    cases g
    rfl
  right_inv := by
    intro g
    cases g
    rfl

noncomputable instance instFintypeRS97Encoding
    {F : Type*} [Field F] [Fintype F] (d r : ℕ) :
    Fintype (RS97Encoding F d r) :=
  Fintype.ofEquiv _ (RS97Encoding.equivDegreeBoundedMvPoly d r).symm

noncomputable instance instDecidableEqRS97Encoding
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d r : ℕ) :
    DecidableEq (RS97Encoding F d r) := by
  classical
  infer_instance

/-- A plane table is low-degree when every bivariate entry has total degree `≤ r`. -/
def PlaneTableDegreeLE {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ) : Prop :=
  ∀ p : AffPlane F d, (T p).totalDegree ≤ r

/-! ### Genuine paper planes -/

/--
The paper's plane set `S₂`: genuine affine 2-flats, represented here by
independent affine-plane charts.

The ambient `AffPlane` type is a lightweight chart type and admits degenerate
parameterizations; this subtype excludes them.
-/
abbrev RS97Plane (F : Type*) [Field F] (d : ℕ) :=
  {p : AffPlane F d // p.Indep}

omit [Fintype F] [DecidableEq F] in
/-- Translate an affine-plane chart by an ambient vector. -/
def AffPlane.translate {d : ℕ} (p : AffPlane F d) (v : Fin d → F) : AffPlane F d where
  base := p.base + v
  dir1 := p.dir1
  dir2 := p.dir2

omit [Fintype F] [DecidableEq F] in
/-- Translating the base point preserves plane nondegeneracy. -/
theorem AffPlane.translate_indep {d : ℕ} (p : AffPlane F d) (v : Fin d → F)
    (hp : p.Indep) :
    (p.translate v).Indep := by
  simpa [AffPlane.translate, AffPlane.Indep] using hp

omit [Fintype F] [DecidableEq F] in
/-- Membership in a translated affine-plane chart. -/
theorem AffPlane.mem_translate_add_iff {d : ℕ} (p : AffPlane F d)
    (v x : Fin d → F) :
    (p.translate v).mem (x + v) ↔ p.mem x := by
  constructor
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    ext i
    have hi := congrFun hst i
    simp [AffPlane.translate, AffPlane.pointAt, Pi.add_apply] at hi ⊢
    linear_combination hi
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    ext i
    have hi := congrFun hst i
    simp [AffPlane.translate, AffPlane.pointAt, Pi.add_apply] at hi ⊢
    linear_combination hi

omit [Fintype F] [DecidableEq F] in
/-- Apply an invertible linear change of ambient coordinates to an affine-plane chart. -/
def AffPlane.mapLinearEquiv {d : ℕ} (p : AffPlane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) : AffPlane F d where
  base := φ p.base
  dir1 := φ p.dir1
  dir2 := φ p.dir2

omit [Fintype F] [DecidableEq F] in
/-- Linear coordinate changes preserve plane nondegeneracy. -/
theorem AffPlane.mapLinearEquiv_indep {d : ℕ} (p : AffPlane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (hp : p.Indep) :
    (p.mapLinearEquiv φ).Indep := by
  intro a b hcomb
  have hmap : φ (a • p.dir1 + b • p.dir2) = 0 := by
    ext i
    have hi := hcomb i
    simpa [AffPlane.mapLinearEquiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
  have horig : a • p.dir1 + b • p.dir2 = 0 := φ.injective (by simpa using hmap)
  exact hp a b (fun i => by
    have hi := congrFun horig i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi)

omit [Fintype F] [DecidableEq F] in
/-- Linear coordinate changes commute with affine-plane parametrisation. -/
theorem AffPlane.pointAt_mapLinearEquiv {d : ℕ} (p : AffPlane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (st : Fin 2 → F) :
    (p.mapLinearEquiv φ).pointAt st = φ (p.pointAt st) := by
  have hpoint :
      p.pointAt st = p.base + st 0 • p.dir1 + st 1 • p.dir2 := by
    ext i
    simp [AffPlane.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpoint]
  ext i
  simp [AffPlane.mapLinearEquiv, AffPlane.pointAt, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]

omit [Fintype F] [DecidableEq F] in
/-- Membership after an invertible linear change of ambient coordinates. -/
theorem AffPlane.mem_mapLinearEquiv_iff {d : ℕ} (p : AffPlane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (x : Fin d → F) :
    (p.mapLinearEquiv φ).mem (φ x) ↔ p.mem x := by
  constructor
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    apply φ.injective
    rw [← AffPlane.pointAt_mapLinearEquiv, hst]
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    rw [← hst]
    exact AffPlane.pointAt_mapLinearEquiv p φ st

omit [Fintype F] [DecidableEq F] in
/-- Direction spans are carried by invertible linear coordinate changes. -/
theorem AffPlane.dirSpan_mapLinearEquiv {d : ℕ} (p : AffPlane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    (p.mapLinearEquiv φ).dirSpan =
      Submodule.map (φ : (Fin d → F) →ₗ[F] (Fin d → F)) p.dirSpan := by
  rw [AffPlane.dirSpan, AffPlane.dirSpan, AffPlane.mapLinearEquiv, LinearMap.map_span]
  congr 1
  ext v
  simp

/-- The finite in-plane direction set is exactly the plane's linear direction span. -/
theorem AffPlane.mem_affPlaneDirections_iff_mem_dirSpan {d : ℕ}
    (p : AffPlane F d) (v : Fin d → F) :
    v ∈ affPlaneDirections p ↔ v ∈ p.dirSpan := by
  rw [mem_affPlaneDirections, AffPlane.dirSpan, Submodule.mem_span_pair]
  constructor
  · rintro ⟨s, t, rfl⟩
    exact ⟨s, t, rfl⟩
  · rintro ⟨s, t, hst⟩
    refine ⟨s, t, ?_⟩
    have hline : p.lineDir s t = s • p.dir1 + t • p.dir2 := by
      ext i
      simp [AffPlane.lineDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hline.trans hst

section LinearEquivSubmodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/--
Linear automorphisms act transitively on submodules of a finite-dimensional
vector space with the same finite dimension.
-/
theorem exists_linearEquiv_map_eq_of_finrank_eq (W₁ W₂ : Submodule K V)
    (h : Module.finrank K W₁ = Module.finrank K W₂) :
    ∃ φ : V ≃ₗ[K] V, Submodule.map (φ : V →ₗ[K] V) W₁ = W₂ := by
  classical
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl W₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl W₂
  have hsum₁ : Module.finrank K W₁ + Module.finrank K C₁ = Module.finrank K V := by
    rw [← Module.finrank_prod]
    exact (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).finrank_eq
  have hsum₂ : Module.finrank K W₂ + Module.finrank K C₂ = Module.finrank K V := by
    rw [← Module.finrank_prod]
    exact (Submodule.prodEquivOfIsCompl W₂ C₂ hC₂).finrank_eq
  have hC : Module.finrank K C₁ = Module.finrank K C₂ := by omega
  let eW : W₁ ≃ₗ[K] W₂ := LinearEquiv.ofFinrankEq _ _ h
  let eC : C₁ ≃ₗ[K] C₂ := LinearEquiv.ofFinrankEq _ _ hC
  let φ : V ≃ₗ[K] V :=
    (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).symm ≪≫ₗ
      (eW.prodCongr eC) ≪≫ₗ (Submodule.prodEquivOfIsCompl W₂ C₂ hC₂)
  refine ⟨φ, ?_⟩
  have hle : Submodule.map (φ : V →ₗ[K] V) W₁ ≤ W₂ := by
    rintro _ ⟨x, hx, rfl⟩
    have hsymm : (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).symm x = (⟨x, hx⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).injective
      rw [LinearEquiv.apply_symm_apply]
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp
    show φ x ∈ W₂
    simp only [φ, LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply, map_zero]
    have hval :
        (W₂.prodEquivOfIsCompl C₂ hC₂) (eW ⟨x, hx⟩, 0) =
          ((eW ⟨x, hx⟩ : W₂) : V) := by
      rw [← LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl]
      simp
    rw [hval]
    exact (eW ⟨x, hx⟩).2
  have hfr :
      Module.finrank K (Submodule.map (φ : V →ₗ[K] V) W₁) =
        Module.finrank K W₂ := by
    rw [LinearEquiv.finrank_map_eq, h]
  exact Submodule.eq_of_le_of_finrank_eq hle hfr

omit [FiniteDimensional K V] in
/-- Membership in a submodule after a linear equivalence, stated via mapped
one-dimensional spans. -/
theorem mem_map_submodule_iff_of_map_span_singleton_eq
    (φ : V ≃ₗ[K] V) {S : Submodule K V} {v w : V}
    (hmap : Submodule.map (φ : V →ₗ[K] V) (Submodule.span K ({v} : Set V)) =
      Submodule.span K ({w} : Set V)) :
    w ∈ Submodule.map (φ : V →ₗ[K] V) S ↔ v ∈ S := by
  constructor
  · intro hwS
    have hspan_le : Submodule.map (φ : V →ₗ[K] V)
        (Submodule.span K ({v} : Set V)) ≤ Submodule.map (φ : V →ₗ[K] V) S := by
      rw [hmap]
      rw [Submodule.span_le]
      intro z hz
      simp at hz
      rcases hz with rfl
      exact hwS
    have hv_map : φ v ∈ Submodule.map (φ : V →ₗ[K] V) S := by
      exact hspan_le ⟨v, Submodule.subset_span (by simp), rfl⟩
    rw [Submodule.mem_map] at hv_map
    rcases hv_map with ⟨u, huS, hu⟩
    have huv : u = v := φ.injective hu
    rwa [huv] at huS
  · intro hvS
    have hspan_le : Submodule.span K ({v} : Set V) ≤ S := by
      rw [Submodule.span_le]
      intro z hz
      simp at hz
      rcases hz with rfl
      exact hvS
    have hmap_le := Submodule.map_mono (f := (φ : V →ₗ[K] V)) hspan_le
    have hw_span : w ∈ Submodule.span K ({w} : Set V) :=
      Submodule.subset_span (by simp)
    have hw_map : w ∈ Submodule.map (φ : V →ₗ[K] V)
        (Submodule.span K ({v} : Set V)) := by
      rwa [hmap]
    exact hmap_le hw_map

end LinearEquivSubmodule

namespace RS97Plane

instance instCoe {d : ℕ} : Coe (RS97Plane F d) (AffPlane F d) :=
  ⟨Subtype.val⟩

noncomputable instance instFintype {d : ℕ} : Fintype (RS97Plane F d) := by
  classical
  unfold RS97Plane
  infer_instance

/-- The standard coordinate plane `span(e₀,e₁)` in `F³`. -/
def coordinatePlane3 (F : Type*) [Field F] : RS97Plane F 3 :=
  ⟨{ base := fun _ => 0
     dir1 := fun i => if i = 0 then 1 else 0
     dir2 := fun i => if i = 1 then 1 else 0 }, by
    intro a b h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    exact ⟨h0, h1⟩⟩

instance instNonemptyDim3 : Nonempty (RS97Plane F 3) :=
  ⟨coordinatePlane3 F⟩

omit [Fintype F] [DecidableEq F] in
/-- A genuine paper plane has injective affine coordinates. -/
theorem pointAt_injective {d : ℕ} (p : RS97Plane F d) :
    Function.Injective (p : AffPlane F d).pointAt :=
  (p : AffPlane F d).pointAt_injective_of_indep p.property

omit [DecidableEq F] in
/-- A genuine paper plane contains exactly `|F|²` points. -/
theorem points_card {d : ℕ} [DecidableEq (Fin d → F)] (p : RS97Plane F d) :
    (p : AffPlane F d).points.card = Fintype.card F ^ 2 :=
  (p : AffPlane F d).points_card_eq_of_indep p.property

omit [Fintype F] [DecidableEq F] in
/-- A genuine paper plane has 2-dimensional direction span. -/
theorem dirSpan_finrank {d : ℕ} (p : RS97Plane F d) :
    Module.finrank F (p : AffPlane F d).dirSpan = 2 :=
  (p : AffPlane F d).dirSpan_finrank_eq_of_indep p.property

omit [Fintype F] [DecidableEq F] in
/-- Translate a genuine paper-plane chart by an ambient vector. -/
def translate {d : ℕ} (p : RS97Plane F d) (v : Fin d → F) : RS97Plane F d :=
  ⟨(p : AffPlane F d).translate v, AffPlane.translate_indep (p : AffPlane F d) v p.property⟩

omit [Fintype F] [DecidableEq F] in
/-- Apply an invertible linear change of ambient coordinates to a genuine plane chart. -/
def mapLinearEquiv {d : ℕ} (p : RS97Plane F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) : RS97Plane F d :=
  ⟨(p : AffPlane F d).mapLinearEquiv φ,
    AffPlane.mapLinearEquiv_indep (p : AffPlane F d) φ p.property⟩

end RS97Plane

/-! ### Geometric paper planes as point sets -/

/--
The paper's `S₂` itself: genuine affine 2-flats as point sets.  Each element is
a finite set of ambient points which has some independent affine-plane chart.
This quotients away duplicate chart presentations while retaining a chosen chart
for coordinate-based table entries.
-/
abbrev RS97PlaneSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :=
  {S : Finset (Fin d → F) // ∃ p : RS97Plane F d, (p : AffPlane F d).points = S}

namespace RS97PlaneSet

noncomputable instance instFintype {d : ℕ} : Fintype (RS97PlaneSet F d) := by
  classical
  unfold RS97PlaneSet
  infer_instance

instance instDecidableEq {d : ℕ} : DecidableEq (RS97PlaneSet F d) := by
  classical
  infer_instance

/-- The standard geometric coordinate plane in `F³`. -/
def coordinatePlane3 (F : Type*) [Field F] [Fintype F] [DecidableEq F] : RS97PlaneSet F 3 :=
  ⟨(RS97Plane.coordinatePlane3 F : AffPlane F 3).points,
    ⟨RS97Plane.coordinatePlane3 F, rfl⟩⟩

instance instNonemptyDim3 : Nonempty (RS97PlaneSet F 3) :=
  ⟨coordinatePlane3 F⟩

/-- A chosen genuine chart for a geometric paper plane. -/
noncomputable def chart {d : ℕ} (P : RS97PlaneSet F d) : RS97Plane F d :=
  Classical.choose P.property

theorem chart_points {d : ℕ} (P : RS97PlaneSet F d) :
    (P.chart : AffPlane F d).points = P.1 :=
  Classical.choose_spec P.property

theorem ext_of_chart_points_eq {d : ℕ} {P Q : RS97PlaneSet F d}
    (h : (P.chart : AffPlane F d).points = (Q.chart : AffPlane F d).points) :
    P = Q := by
  apply Subtype.ext
  rw [← P.chart_points, ← Q.chart_points]
  exact h

theorem chart_injective {d : ℕ} :
    Function.Injective (fun P : RS97PlaneSet F d => (P.chart : AffPlane F d)) := by
  intro P Q hchart
  exact ext_of_chart_points_eq (congrArg AffPlane.points hchart)

/-- Translate a geometric paper plane by an ambient vector. -/
noncomputable def translate {d : ℕ} (P : RS97PlaneSet F d) (v : Fin d → F) :
    RS97PlaneSet F d :=
  ⟨(RS97Plane.translate P.chart v : AffPlane F d).points,
    ⟨RS97Plane.translate P.chart v, rfl⟩⟩

/-- Membership in a translated geometric paper plane. -/
theorem mem_translate_add_iff {d : ℕ} (P : RS97PlaneSet F d) (v x : Fin d → F) :
    x + v ∈ (translate P v).1 ↔ x ∈ P.1 := by
  change x + v ∈ ((P.chart : AffPlane F d).translate v).points ↔ x ∈ P.1
  rw [← P.chart_points, AffPlane.mem_points, AffPlane.mem_points]
  exact AffPlane.mem_translate_add_iff (P.chart : AffPlane F d) v x

/-- Translating by `v` and then by `-v` recovers the same geometric plane. -/
theorem translate_neg_translate {d : ℕ} (P : RS97PlaneSet F d) (v : Fin d → F) :
    translate (translate P v) (-v) = P := by
  apply Subtype.ext
  ext x
  have hcancel : x + v + (-v) = x := by
    ext i
    simp [Pi.add_apply]
  calc
    x ∈ (translate (translate P v) (-v)).1
        ↔ x + v ∈ (translate P v).1 := by
          have hstep := mem_translate_add_iff (translate P v) (-v) (x + v)
          rw [hcancel] at hstep
          exact hstep
    _ ↔ x ∈ P.1 := mem_translate_add_iff P v x

/-- Translations act as permutations of the geometric paper-plane space. -/
noncomputable def translateEquiv {d : ℕ} (v : Fin d → F) :
    RS97PlaneSet F d ≃ RS97PlaneSet F d where
  toFun P := translate P v
  invFun P := translate P (-v)
  left_inv P := translate_neg_translate P v
  right_inv P := by
    simpa using translate_neg_translate P (-v)

/-- Apply an invertible linear coordinate change to a geometric paper plane. -/
noncomputable def mapLinearEquiv {d : ℕ} (P : RS97PlaneSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) : RS97PlaneSet F d :=
  ⟨(RS97Plane.mapLinearEquiv P.chart φ : AffPlane F d).points,
    ⟨RS97Plane.mapLinearEquiv P.chart φ, rfl⟩⟩

/-- Membership in a linearly transformed geometric paper plane. -/
theorem mem_mapLinearEquiv_iff {d : ℕ} (P : RS97PlaneSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (x : Fin d → F) :
    φ x ∈ (mapLinearEquiv P φ).1 ↔ x ∈ P.1 := by
  change φ x ∈ ((P.chart : AffPlane F d).mapLinearEquiv φ).points ↔ x ∈ P.1
  rw [← P.chart_points, AffPlane.mem_points, AffPlane.mem_points]
  exact AffPlane.mem_mapLinearEquiv_iff (P.chart : AffPlane F d) φ x

/-- Linear coordinate changes act as permutations of geometric paper planes. -/
noncomputable def mapLinearEquivEquiv {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    RS97PlaneSet F d ≃ RS97PlaneSet F d where
  toFun P := mapLinearEquiv P φ
  invFun P := mapLinearEquiv P φ.symm
  left_inv P := by
    apply Subtype.ext
    ext x
    calc
      x ∈ (mapLinearEquiv (mapLinearEquiv P φ) φ.symm).1
          ↔ φ x ∈ (mapLinearEquiv P φ).1 := by
            simpa using mem_mapLinearEquiv_iff (mapLinearEquiv P φ) φ.symm (φ x)
      _ ↔ x ∈ P.1 := mem_mapLinearEquiv_iff P φ x
  right_inv P := by
    apply Subtype.ext
    ext x
    calc
      x ∈ (mapLinearEquiv (mapLinearEquiv P φ.symm) φ).1
          ↔ φ.symm x ∈ (mapLinearEquiv P φ.symm).1 := by
            simpa using mem_mapLinearEquiv_iff (mapLinearEquiv P φ.symm) φ (φ.symm x)
      _ ↔ x ∈ P.1 := by
            simpa using mem_mapLinearEquiv_iff P φ.symm x

/--
The number of genuine affine planes containing a point is independent of the
point.  This is the translation symmetry used in the paper's `S₂` count.
-/
theorem pointFiber_card_eq {d : ℕ} (x y : Fin d → F) :
    ((Finset.univ : Finset (RS97PlaneSet F d)).filter (fun P => x ∈ P.1)).card =
      ((Finset.univ : Finset (RS97PlaneSet F d)).filter (fun P => y ∈ P.1)).card := by
  classical
  let v : Fin d → F := y - x
  have hxy : x + v = y := by
    ext i
    simp [v, Pi.add_apply, Pi.sub_apply]
  apply Finset.card_equiv (translateEquiv (F := F) v)
  intro P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hxy]
  change x ∈ P.1 ↔ x + v ∈ (translate P v).1
  rw [mem_translate_add_iff]

/-- A geometric paper plane contains exactly `|F|²` ambient points. -/
theorem points_card {d : ℕ} (P : RS97PlaneSet F d) :
    P.1.card = Fintype.card F ^ 2 := by
  rw [← P.chart_points]
  exact RS97Plane.points_card P.chart

/-- Points covered by a finite family of geometric paper planes. -/
def covers {d : ℕ} (Y : Finset (RS97PlaneSet F d)) (x : Fin d → F) : Prop :=
  ∃ P ∈ Y, x ∈ P.1

/-- The fraction of `F^d` covered by a finite family of geometric paper planes. -/
def coverFraction {d : ℕ} (Y : Finset (RS97PlaneSet F d)) : ℝ :=
  eventProb (covers Y)

theorem coverFraction_eq_planeCoverFraction_chartImage {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) :
    coverFraction Y =
      planeCoverFraction (Y.image fun P : RS97PlaneSet F d => (P.chart : AffPlane F d)) := by
  classical
  unfold coverFraction covers planeCoverFraction
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨P, hP, hxP⟩
    refine ⟨(P.chart : AffPlane F d), Finset.mem_image.mpr ⟨P, hP, rfl⟩, ?_⟩
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    exact hxP
  · rintro ⟨p, hp, hxp⟩
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
    refine ⟨P, hP, ?_⟩
    rw [← RS97PlaneSet.chart_points, AffPlane.mem_points]
    exact hxp

/-- The chart image of a geometric-plane family covers exactly the same points. -/
theorem chartImage_biUnion_points_eq {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) :
    (Y.image fun P : RS97PlaneSet F d => (P.chart : AffPlane F d)).biUnion
        AffPlane.points =
      Y.biUnion (fun P : RS97PlaneSet F d => P.1) := by
  classical
  ext x
  constructor
  · intro hx
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨p, hp, hxp⟩
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
    refine ⟨P, hP, ?_⟩
    rw [← P.chart_points]
    exact hxp
  · intro hx
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨P, hP, hxP⟩
    refine ⟨(P.chart : AffPlane F d), Finset.mem_image.mpr ⟨P, hP, rfl⟩, ?_⟩
    rw [P.chart_points]
    exact hxP

/-- Passing from geometric planes to their chosen charts preserves cardinality. -/
theorem chartImage_card {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) :
    (Y.image fun P : RS97PlaneSet F d => (P.chart : AffPlane F d)).card = Y.card := by
  rw [Finset.card_image_of_injective _ chart_injective]

/--
The covered fraction of a geometric-plane family is the number of ambient
points in its union divided by `|F^d|`.
-/
theorem coverFraction_eq_biUnion {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) :
    coverFraction Y =
      ((Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card : ℝ) /
        (Fintype.card (Fin d → F) : ℝ) := by
  rw [coverFraction_eq_planeCoverFraction_chartImage]
  rw [planeCoverFraction_eq_biUnion]
  rw [chartImage_biUnion_points_eq]

/--
Lower bound on geometric-plane coverage by any lower bound on the number of
covered ambient points.
-/
theorem coverFraction_ge {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) {m : ℕ}
    (hm : m ≤ (Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card) :
    (m : ℝ) / (Fintype.card (Fin d → F) : ℝ) ≤ coverFraction Y := by
  rw [coverFraction_eq_biUnion]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)

/--
Total incidences between a finite family of geometric paper planes and ambient
points, counted by points.  This is the double-counting identity behind the
coverage step in RS97 Lemma 4.
-/
theorem sum_pointMultiplicities_eq {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) :
    (∑ x : Fin d → F, (Y.filter (fun P => x ∈ P.1)).card) =
      Y.card * Fintype.card F ^ 2 := by
  classical
  calc
    (∑ x : Fin d → F, (Y.filter (fun P => x ∈ P.1)).card)
        = ∑ x : Fin d → F, ∑ P ∈ Y, if x ∈ P.1 then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [Finset.card_filter]
    _ = ∑ P ∈ Y, ∑ x : Fin d → F, if x ∈ P.1 then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ P ∈ Y, P.1.card := by
          apply Finset.sum_congr rfl
          intro P _hP
          have hfilter :
              (Finset.univ.filter (fun x : Fin d → F => x ∈ P.1)) = P.1 := by
            ext x
            simp
          rw [← Finset.card_filter, hfilter]
    _ = Y.card * Fintype.card F ^ 2 := by
          rw [Finset.sum_congr rfl (fun P _hP => points_card P)]
          rw [Finset.sum_const, smul_eq_mul]

/--
For the geometric `S₂` sampler in `F³`, the probability that a random genuine
plane contains a fixed point is exactly `1 / |F|`.  This is the paper's first
incidence count in Claim 3.
-/
theorem eventProb_mem_dim3_eq_inv_card (x : Fin 3 → F) :
    eventProb (fun P : RS97PlaneSet F 3 => x ∈ P.1) =
      1 / (Fintype.card F : ℝ) := by
  classical
  let c := ((Finset.univ : Finset (RS97PlaneSet F 3)).filter (fun P => x ∈ P.1)).card
  let N := Fintype.card (RS97PlaneSet F 3)
  let q := Fintype.card F
  have hfiber :
      ∀ y : Fin 3 → F,
        ((Finset.univ : Finset (RS97PlaneSet F 3)).filter (fun P => y ∈ P.1)).card =
          c := by
    intro y
    simpa [c] using pointFiber_card_eq (F := F) y x
  have hsum := sum_pointMultiplicities_eq (F := F)
    (Y := (Finset.univ : Finset (RS97PlaneSet F 3)))
  have hsum_const :
      (∑ y : Fin 3 → F,
          ((Finset.univ : Finset (RS97PlaneSet F 3)).filter (fun P => y ∈ P.1)).card) =
        ∑ _y : Fin 3 → F, c := by
    apply Finset.sum_congr rfl
    intro y _hy
    exact hfiber y
  have hcount :
      Fintype.card (Fin 3 → F) * c = N * q ^ 2 := by
    calc
      Fintype.card (Fin 3 → F) * c
          = ∑ _y : Fin 3 → F, c := by
            simp [Finset.sum_const]
      _ = ∑ y : Fin 3 → F,
            ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
              (fun P => y ∈ P.1)).card := hsum_const.symm
      _ = (Finset.univ : Finset (RS97PlaneSet F 3)).card * Fintype.card F ^ 2 := hsum
      _ = N * q ^ 2 := by
        simp [N, q]
  have hcard_points : Fintype.card (Fin 3 → F) = q ^ 3 := by
    simp [q]
  have hcount' : q ^ 3 * c = N * q ^ 2 := by
    simpa [hcard_points] using hcount
  have hq_pos_nat : 0 < q := by
    exact Fintype.card_pos_iff.mpr inferInstance
  have hN_pos_nat : 0 < N := by
    exact Fintype.card_pos_iff.mpr inferInstance
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hcount_real : (q : ℝ) ^ 3 * (c : ℝ) = (N : ℝ) * (q : ℝ) ^ 2 := by
    exact_mod_cast hcount'
  have hratio : (c : ℝ) / (N : ℝ) = 1 / (q : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hq2_ne : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
    have hlinear : (q : ℝ) * (c : ℝ) = (N : ℝ) := by
      have hcancel_eq :
          (q : ℝ) ^ 2 * ((q : ℝ) * (c : ℝ)) =
            (q : ℝ) ^ 2 * (N : ℝ) := by
        calc
          (q : ℝ) ^ 2 * ((q : ℝ) * (c : ℝ))
            = (q : ℝ) ^ 3 * (c : ℝ) := by ring
          _ = (N : ℝ) * (q : ℝ) ^ 2 := hcount_real
          _ = (q : ℝ) ^ 2 * (N : ℝ) := by ring
      exact (mul_right_inj' hq2_ne).mp hcancel_eq
    field_simp [hN_ne, hq_ne]
    nlinarith
  have hprob :
      eventProb (fun P : RS97PlaneSet F 3 => x ∈ P.1) = (c : ℝ) / (N : ℝ) := by
    unfold eventProb Probability.avg
    have h_eq :
        (fun P : RS97PlaneSet F 3 =>
          @ite ℝ (x ∈ P.1) (Classical.propDecidable (x ∈ P.1)) 1 0) =
            (fun P : RS97PlaneSet F 3 => @ite ℝ (x ∈ P.1) (inferInstance) 1 0) := by
      funext P
      congr 1
    rw [h_eq, Finset.sum_boole]
  rw [hprob]
  exact hratio

/--
The same incidence count, restricted to the covered point set.  Points
outside the union have multiplicity zero.
-/
theorem sum_coveredPointMultiplicities_eq {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) :
    (∑ x ∈ Y.biUnion (fun P : RS97PlaneSet F d => P.1),
        (Y.filter (fun P => x ∈ P.1)).card) =
      Y.card * Fintype.card F ^ 2 := by
  classical
  set U := Y.biUnion (fun P : RS97PlaneSet F d => P.1) with hU
  have hsubset : U ⊆ (Finset.univ : Finset (Fin d → F)) := by
    intro x _hx
    simp
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin d → F)), x ∉ U →
      (Y.filter (fun P => x ∈ P.1)).card = 0 := by
    intro x _hx hxU
    have hfilter : Y.filter (fun P => x ∈ P.1) = ∅ := by
      ext P
      constructor
      · intro hP
        rw [Finset.mem_filter] at hP
        exact False.elim (hxU (by
          rw [hU, Finset.mem_biUnion]
          exact ⟨P, hP.1, hP.2⟩))
      · intro hP
        simp at hP
    rw [hfilter]
    simp
  have hsum :
      (∑ x : Fin d → F, (Y.filter (fun P => x ∈ P.1)).card) =
        ∑ x ∈ U, (Y.filter (fun P => x ∈ P.1)).card := by
    exact (Finset.sum_subset hsubset hzero).symm
  rw [← hsum, sum_pointMultiplicities_eq]

/--
If no ambient point is covered by more than `k` geometric planes from `Y`, then
the covered point set has the expected double-counting lower bound.
-/
theorem biUnion_points_card_ge_of_multiplicity_le {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) (k : ℕ)
    (hmult : ∀ x : Fin d → F,
      (Y.filter (fun P => x ∈ P.1)).card ≤ k) :
    Y.card * Fintype.card F ^ 2 ≤
      k * (Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card := by
  classical
  set U := Y.biUnion (fun P : RS97PlaneSet F d => P.1) with hU
  have hI_eq :
      (∑ x ∈ U, (Y.filter (fun P => x ∈ P.1)).card) =
        Y.card * Fintype.card F ^ 2 := by
    simpa [hU] using sum_coveredPointMultiplicities_eq Y
  have hI_le :
      (∑ x ∈ U, (Y.filter (fun P => x ∈ P.1)).card) ≤ k * U.card := by
    calc
      (∑ x ∈ U, (Y.filter (fun P => x ∈ P.1)).card)
          ≤ ∑ _x ∈ U, k :=
            Finset.sum_le_sum (fun x _hx => hmult x)
      _ = k * U.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← hI_eq]
  exact hI_le

/--
Plane-set density implies coverage under a bounded point multiplicity condition.
This is the `S₂` version of the double-counting step behind Lemma 4's coverage
hypothesis.
-/
theorem density_imp_cover_multiplicity {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) (r k : ℕ) (hk : 0 < k)
    (hmult : ∀ x : Fin d → F,
      (Y.filter (fun P => x ∈ P.1)).card ≤ k)
    (hcount :
      (r : ℝ) / (Fintype.card F : ℝ) <
        ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) /
          ((k : ℝ) * (Fintype.card (Fin d → F) : ℝ))) :
    (r : ℝ) / (Fintype.card F : ℝ) < coverFraction Y := by
  classical
  have hge := biUnion_points_card_ge_of_multiplicity_le Y k hmult
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcov := coverFraction_ge Y (le_refl (Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card)
  refine lt_of_lt_of_le hcount (le_trans ?_ hcov)
  have hdomR : (0 : ℝ) ≤ (Fintype.card (Fin d → F) : ℝ) := by
    exact_mod_cast Nat.zero_le _
  have hbiR : ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) ≤
      (k : ℝ) * ((Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card : ℝ) := by
    have h := hge
    push_cast
    exact_mod_cast h
  rcases eq_or_lt_of_le hdomR with hdom | hdom
  · rw [← hdom]
    simp
  · have hkD : (0 : ℝ) < (k : ℝ) * (Fintype.card (Fin d → F) : ℝ) :=
      mul_pos hkR hdom
    calc
      ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) /
            ((k : ℝ) * (Fintype.card (Fin d → F) : ℝ))
          ≤ ((k : ℝ) *
                ((Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card : ℝ)) /
              ((k : ℝ) * (Fintype.card (Fin d → F) : ℝ)) :=
            div_le_div_of_nonneg_right hbiR (le_of_lt hkD)
      _ = ((Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card : ℝ) /
              (Fintype.card (Fin d → F) : ℝ) := by
            rw [mul_div_mul_left _ _ (ne_of_gt hkR)]

/--
Point-set density implies coverage for the paper plane set `S₂`: if `Y` covers
at least `m` ambient points and `m/|F^d|` exceeds `r/|F|`, then `Y` satisfies
the coverage hypothesis of Lemma 4.
-/
theorem density_imp_cover {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) (r m : ℕ)
    (hpoints : m ≤ (Y.biUnion (fun P : RS97PlaneSet F d => P.1)).card)
    (hcount :
      (r : ℝ) / (Fintype.card F : ℝ) <
        (m : ℝ) / (Fintype.card (Fin d → F) : ℝ)) :
    (r : ℝ) / (Fintype.card F : ℝ) < coverFraction Y :=
  lt_of_lt_of_le hcount (coverFraction_ge Y hpoints)

/--
In `F³`, any finite family of genuine paper planes covers at least its density
inside the full paper plane set `S₂`.

Double count plane-point incidences.  Every selected plane contributes `|F|²`
points, while the fixed-point incidence count says at most a `1/|F|` fraction of
all paper planes can contain any one point.  Therefore the union of the selected
planes has point-density at least `|Y|/|S₂|`.
-/
theorem coverFraction_ge_density_dim3
    (Y : Finset (RS97PlaneSet F 3)) :
    (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) ≤ coverFraction Y := by
  classical
  let U := Y.biUnion (fun P : RS97PlaneSet F 3 => P.1)
  let N := Fintype.card (RS97PlaneSet F 3)
  let q := Fintype.card F
  have hq_pos_nat : 0 < q := by
    exact Fintype.card_pos_iff.mpr inferInstance
  have hN_pos_nat : 0 < N := by
    exact Fintype.card_pos_iff.mpr inferInstance
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hpointFiber :
      ∀ x : Fin 3 → F,
        (((Finset.univ : Finset (RS97PlaneSet F 3)).filter
            (fun P => x ∈ P.1)).card : ℝ) = (N : ℝ) / (q : ℝ) := by
    intro x
    let c :=
      ((Finset.univ : Finset (RS97PlaneSet F 3)).filter (fun P => x ∈ P.1)).card
    have hprob_card :
        eventProb (fun P : RS97PlaneSet F 3 => x ∈ P.1) = (c : ℝ) / (N : ℝ) := by
      unfold eventProb Probability.avg
      have h_eq :
          (fun P : RS97PlaneSet F 3 =>
            @ite ℝ (x ∈ P.1) (Classical.propDecidable (x ∈ P.1)) 1 0) =
              (fun P : RS97PlaneSet F 3 => @ite ℝ (x ∈ P.1) (inferInstance) 1 0) := by
        funext P
        congr 1
      rw [h_eq, Finset.sum_boole]
    have hprob := eventProb_mem_dim3_eq_inv_card (F := F) x
    have hratio : (c : ℝ) / (N : ℝ) = 1 / (q : ℝ) := by
      simpa [N, q] using hprob_card.symm.trans hprob
    have hlinear : (q : ℝ) * (c : ℝ) = (N : ℝ) := by
      field_simp [hN_ne, hq_ne] at hratio
      linarith
    have hc : (c : ℝ) = (N : ℝ) / (q : ℝ) := by
      field_simp [hq_ne]
      rw [mul_comm]
      exact hlinear
    simpa [c, N, q] using hc
  have hI :
      (∑ x ∈ U, ((Y.filter (fun P => x ∈ P.1)).card : ℝ)) =
        (Y.card : ℝ) * (q : ℝ) ^ 2 := by
    have hnat := sum_coveredPointMultiplicities_eq (F := F) Y
    have hreal := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa [U, q, Nat.cast_mul, Nat.cast_pow] using hreal
  have hsum_le :
      (∑ x ∈ U, ((Y.filter (fun P => x ∈ P.1)).card : ℝ)) ≤
        ∑ _x ∈ U, (N : ℝ) / (q : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro x _hx
    calc
      ((Y.filter (fun P => x ∈ P.1)).card : ℝ)
          ≤ (((Finset.univ : Finset (RS97PlaneSet F 3)).filter
              (fun P => x ∈ P.1)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (by
              intro P hP
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (Finset.mem_filter.mp hP).2)
      _ = (N : ℝ) / (q : ℝ) := hpointFiber x
  have hinc :
      (Y.card : ℝ) * (q : ℝ) ^ 2 ≤ (U.card : ℝ) * ((N : ℝ) / (q : ℝ)) := by
    calc
      (Y.card : ℝ) * (q : ℝ) ^ 2
          = ∑ x ∈ U, ((Y.filter (fun P => x ∈ P.1)).card : ℝ) := hI.symm
      _ ≤ ∑ _x ∈ U, (N : ℝ) / (q : ℝ) := hsum_le
      _ = (U.card : ℝ) * ((N : ℝ) / (q : ℝ)) := by
            simp [nsmul_eq_mul]
  have hmain :
      (Y.card : ℝ) * (q : ℝ) ^ 3 ≤ (U.card : ℝ) * (N : ℝ) := by
    calc
      (Y.card : ℝ) * (q : ℝ) ^ 3
          = ((Y.card : ℝ) * (q : ℝ) ^ 2) * (q : ℝ) := by ring
      _ ≤ ((U.card : ℝ) * ((N : ℝ) / (q : ℝ))) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right hinc (le_of_lt hq_pos)
      _ = (U.card : ℝ) * (N : ℝ) := by field_simp [hq_ne]
  rw [coverFraction_eq_biUnion]
  have hdomain :
      (Fintype.card (Fin 3 → F) : ℝ) = (q : ℝ) ^ 3 := by
    simp [q]
  rw [hdomain]
  field_simp [hN_ne, pow_ne_zero 3 hq_ne]
  simpa [U, N, mul_comm, mul_left_comm, mul_assoc] using hmain

/--
The paper's large-clique density hypothesis implies the point-cover threshold
used by the uniqueness half of Lemma 4.
-/
theorem density_add_inv_imp_cover_dim3
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) <
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    (r : ℝ) / (Fintype.card F : ℝ) < coverFraction Y := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card F)
  have hlt_alpha :
      (r : ℝ) / (Fintype.card F : ℝ) <
        (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
    linarith [one_div_pos.mpr hq_pos]
  exact lt_of_lt_of_le (lt_trans hlt_alpha hdense) (coverFraction_ge_density_dim3 Y)

/--
The same coverage threshold, phrased for the chosen raw-chart image of a
geometric `S₂` family.
-/
theorem density_add_inv_imp_planeCoverFraction_chartImage_dim3
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) <
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    (r : ℝ) / (Fintype.card F : ℝ) <
      planeCoverFraction (Y.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3)) := by
  rw [← coverFraction_eq_planeCoverFraction_chartImage]
  exact density_add_inv_imp_cover_dim3 Y r hdense

end RS97PlaneSet

omit [Fintype F] [DecidableEq F] in
/--
Restricting a degree-`≤ r` plane-table entry to any affine line in the plane
coordinates remains a univariate polynomial of degree `≤ r`.
-/
theorem PlaneTableDegreeLE.lineRestriction_natDegree_le {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    (p : AffPlane F d) (ℓ : AffLine F 2) :
    (restrictToLine (T p) ℓ).natDegree ≤ r :=
  (restrictToLine_natDegree_le (T p) ℓ).trans (hT p)

/--
For low-degree plane-table entries, if two affine coordinate-line restrictions
disagree somewhere, then agreement at a uniformly random line parameter has
probability at most `r / |F|`.
-/
theorem PlaneTableDegreeLE.twoLineAgreementProb_le_of_disagree_at_param {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    (p q : AffPlane F d) (ℓp ℓq : AffLine F 2)
    (hdis : ∃ t : F,
      MvPolynomial.eval (ℓp.pointAt t) (T p) ≠
        MvPolynomial.eval (ℓq.pointAt t) (T q)) :
    twoLineAgreementProb (T p) (T q) ℓp ℓq ≤ (r : ℝ) / (Fintype.card F : ℝ) :=
  twoLineAgreementProb_le_of_exists_disagree (T p) (T q) ℓp ℓq r (hT p) (hT q) hdis

/--
Two affine coordinate lines, one in each plane chart, are aligned
parameterizations of the common intersection of `p` and `q`.

The first field says equal parameters give the same ambient point.  The second
field says every shared ambient point, with any pair of plane-coordinate
witnesses, is reached by some common parameter.  This is the exact geometric
input needed to turn failure of `planesAgreeOnInter` into a one-variable
disagreement along the intersection line.
-/
structure IntersectionLineCharts {d : ℕ}
    (p q : AffPlane F d) (ℓp ℓq : AffLine F 2) : Prop where
  samePoint : ∀ t : F, p.pointAt (ℓp.pointAt t) = q.pointAt (ℓq.pointAt t)
  covers :
    ∀ (x : Fin d → F) (st su : Fin 2 → F),
      p.pointAt st = x → q.pointAt su = x →
      ∃ t : F, ℓp.pointAt t = st ∧ ℓq.pointAt t = su

omit [Fintype F] [DecidableEq F] in
/--
Aligned coordinate-line charts turn agreement on the common plane intersection
into the one-variable statement that the two chart restrictions agree for every
parameter.
-/
theorem planesAgreeOnInter_iff_forall_intersectionLineCharts {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) :
    planesAgreeOnInter (T p) (T q) p q ↔
      ∀ t : F,
        MvPolynomial.eval (ℓp.pointAt t) (T p) =
          MvPolynomial.eval (ℓq.pointAt t) (T q) := by
  constructor
  · intro hagree t
    exact hagree (p.pointAt (ℓp.pointAt t)) (ℓp.pointAt t) (ℓq.pointAt t) rfl
      (hcharts.samePoint t).symm
  · intro heq x st su hst hsu
    obtain ⟨t, htp, htq⟩ := hcharts.covers x st su hst hsu
    rw [← htp, ← htq]
    exact heq t

omit [Fintype F] [DecidableEq F] in
theorem exists_disagree_param_of_not_planesAgreeOnInter {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planesAgreeOnInter (T p) (T q) p q) :
    ∃ t : F,
      MvPolynomial.eval (ℓp.pointAt t) (T p) ≠
        MvPolynomial.eval (ℓq.pointAt t) (T q) := by
  by_contra hnone
  apply hnot
  rw [planesAgreeOnInter_iff_forall_intersectionLineCharts hcharts]
  intro t
  by_contra hneq
  exact hnone ⟨t, hneq⟩

theorem PlaneTableDegreeLE.twoLineAgreementProb_le_of_not_planesAgreeOnInter {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planesAgreeOnInter (T p) (T q) p q) :
    twoLineAgreementProb (T p) (T q) ℓp ℓq ≤ (r : ℝ) / (Fintype.card F : ℝ) :=
  hT.twoLineAgreementProb_le_of_disagree_at_param p q ℓp ℓq
    (exists_disagree_param_of_not_planesAgreeOnInter hcharts hnot)

/--
Cardinality form of the same argument: when two low-degree plane-table entries
do not agree on their common intersection, their aligned coordinate-line
restrictions agree at at most `r` parameters.
-/
theorem PlaneTableDegreeLE.twoLineAgreeSet_card_le_of_not_planesAgreeOnInter {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planesAgreeOnInter (T p) (T q) p q) :
    (twoLineAgreeSet (T p) (T q) ℓp ℓq).card ≤ r :=
  twoLineAgreeSet_card_le_of_exists_disagree (T p) (T q) ℓp ℓq r (hT p) (hT q)
    (exists_disagree_param_of_not_planesAgreeOnInter hcharts hnot)

/--
Cardinality form of the paper's disagreement set `ℓ'`: if two low-degree
plane-table entries fail to agree on their common intersection, then the set of
parameters where their aligned restrictions disagree has size at least
`|F| - r`.
-/
theorem PlaneTableDegreeLE.twoLineDisagreeSet_card_ge_of_not_planesAgreeOnInter
    {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planesAgreeOnInter (T p) (T q) p q) :
    Fintype.card F - r ≤ (twoLineDisagreeSet (T p) (T q) ℓp ℓq).card :=
  twoLineDisagreeSet_card_ge_of_exists_disagree (T p) (T q) ℓp ℓq r (hT p) (hT q)
    (exists_disagree_param_of_not_planesAgreeOnInter hcharts hnot)

/-- A global encoding restricts to the plane table at `p`. -/
def RS97Encoding.restrictsTo {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (p : AffPlane F d) (g : RS97Encoding F d r) : Prop :=
  restrictsToPlane (g : MvPolynomial (Fin d) F) p (T p)

/-! ### Single-plane extension -/

omit [Fintype F] [DecidableEq F] in
lemma finsupp_prod_totalDegree_le_sum_of_totalDegree_le_one
    {σ τ : Type*} (m : σ →₀ ℕ) (f : σ → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (m.prod fun i k => f i ^ k).totalDegree ≤ m.sum (fun _ k => k) := by
  classical
  rw [Finsupp.prod_of_support_subset m (s := m.support) (by intro i hi; exact hi)]
  · calc
      (∏ x ∈ m.support, f x ^ m x).totalDegree
          ≤ ∑ x ∈ m.support, (f x ^ m x).totalDegree :=
            MvPolynomial.totalDegree_finsetProd m.support (fun x => f x ^ m x)
      _ ≤ ∑ x ∈ m.support, m x := by
          refine Finset.sum_le_sum ?_
          intro x _hx
          calc
            (f x ^ m x).totalDegree ≤ m x * (f x).totalDegree :=
              MvPolynomial.totalDegree_pow (f x) (m x)
            _ ≤ m x * 1 := Nat.mul_le_mul_left (m x) (hf x)
            _ = m x := Nat.mul_one (m x)
      _ = m.sum (fun _ k => k) := by
          rfl
  · intro _ _
    simp

omit [Fintype F] [DecidableEq F] in
/--
Substituting affine-linear coordinate polynomials into a multivariate
polynomial does not increase total degree.
-/
lemma mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one
    {σ τ : Type*} (P : MvPolynomial σ F) (f : σ → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) :
    ((MvPolynomial.aeval f) P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp_rw [map_sum, MvPolynomial.aeval_monomial]
  refine MvPolynomial.totalDegree_finsetSum_le (R := F) (σ := τ)
    (s := P.support) (d := P.totalDegree) ?_
  intro m hm
  calc
    ((algebraMap F (MvPolynomial τ F)) ((P).coeff (m)) *
        m.prod fun i k => f i ^ k).totalDegree
        ≤ ((algebraMap F (MvPolynomial τ F)) ((P).coeff (m))).totalDegree +
            (m.prod fun i k => f i ^ k).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + m.sum (fun _ k => k) := by
        rw [MvPolynomial.algebraMap_eq F τ, MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left
          (finsupp_prod_totalDegree_le_sum_of_totalDegree_le_one m f hf) 0
    _ = m.sum (fun _ k => k) := by rw [zero_add]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

omit [Fintype F] [DecidableEq F] in
/-- The linear direction map of an affine-plane chart. -/
def AffPlane.dirLinearMap {d : ℕ} (p : AffPlane F d) :
    (Fin 2 → F) →ₗ[F] (Fin d → F) where
  toFun st := fun i => st 0 * p.dir1 i + st 1 * p.dir2 i
  map_add' := by
    intro st su
    ext i
    simp
    ring
  map_smul' := by
    intro c st
    ext i
    simp
    ring

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.dirLinearMap_apply {d : ℕ} (p : AffPlane F d) (st : Fin 2 → F)
    (i : Fin d) :
    p.dirLinearMap st i = st 0 * p.dir1 i + st 1 * p.dir2 i :=
  rfl

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.dirLinearMap_ker_eq_bot_of_indep {d : ℕ}
    {p : AffPlane F d} (hp : p.Indep) :
    LinearMap.ker p.dirLinearMap = ⊥ := by
  refine LinearMap.ker_eq_bot.mpr ?_
  intro st su hst
  have hzero : ∀ i, (st 0 - su 0) * p.dir1 i + (st 1 - su 1) * p.dir2 i = 0 := by
    intro i
    have hi := congrFun hst i
    simp [AffPlane.dirLinearMap] at hi ⊢
    linear_combination hi
  obtain ⟨h0, h1⟩ := hp _ _ hzero
  funext j
  fin_cases j
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

omit [Fintype F] [DecidableEq F] in
/-- The affine-linear polynomial `x ↦ L (x - base)` on `F^d`, written as
`C (-(L base)) + ∑ i, C (L eᵢ) * X i`. -/
noncomputable def affineLinearFormPoly {d : ℕ}
    (L : (Fin d → F) →ₗ[F] F) (base : Fin d → F) :
    MvPolynomial (Fin d) F :=
  MvPolynomial.C (-(L base)) +
    ∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i

omit [Fintype F] [DecidableEq F] in
theorem affineLinearFormPoly_totalDegree_le_one {d : ℕ}
    (L : (Fin d → F) →ₗ[F] F) (base : Fin d → F) :
    (affineLinearFormPoly L base).totalDegree ≤ 1 := by
  classical
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  refine max_le ?_ ?_
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro i _hi
    calc
      (MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i).totalDegree
          ≤ (MvPolynomial.C (L (Pi.single i 1))).totalDegree +
              (MvPolynomial.X i : MvPolynomial (Fin d) F).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ = 0 + 1 := by
            rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := by rw [zero_add]

omit [Fintype F] [DecidableEq F] in
theorem affineLinearFormPoly_eval {d : ℕ}
    (L : (Fin d → F) →ₗ[F] F) (base x : Fin d → F) :
    MvPolynomial.eval x (affineLinearFormPoly L base) = L (x - base) := by
  classical
  have hcoords :
      L x = ∑ i : Fin d, x i * L (Pi.single i 1) := by
    calc
      L x = L (∑ i : Fin d, Pi.single i (x i)) := by
        rw [Finset.univ_sum_single]
      _ = ∑ i : Fin d, L (Pi.single i (x i)) := by
        rw [map_sum]
      _ = ∑ i : Fin d, x i * L (Pi.single i 1) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        have hsingle : Pi.single i (x i) = x i • Pi.single i (1 : F) := by
          ext j
          by_cases hji : j = i <;> simp [hji]
        rw [hsingle, map_smul]
        simp [smul_eq_mul]
  rw [map_sub, hcoords]
  simp [affineLinearFormPoly, mul_comm, sub_eq_add_neg, add_comm]

omit [Fintype F] [DecidableEq F] in
/--
Every low-degree bivariate table entry on a genuine affine-plane chart extends
to an ambient low-degree encoding with the same total-degree bound.
-/
theorem exists_rs97Encoding_restrictsToPlane_of_indep {d r : ℕ}
    {p : AffPlane F d} (hp : p.Indep) {P : MvPolynomial (Fin 2) F}
    (hPdeg : P.totalDegree ≤ r) :
    ∃ g : RS97Encoding F d r, restrictsToPlane (g : MvPolynomial (Fin d) F) p P := by
  classical
  obtain ⟨L, hL⟩ :=
    LinearMap.exists_leftInverse_of_injective p.dirLinearMap
      (p.dirLinearMap_ker_eq_bot_of_indep hp)
  let coord : Fin 2 → MvPolynomial (Fin d) F :=
    fun j => affineLinearFormPoly (((LinearMap.proj j).comp L)) p.base
  have hcoord_deg : ∀ j, (coord j).totalDegree ≤ 1 := by
    intro j
    exact affineLinearFormPoly_totalDegree_le_one (((LinearMap.proj j).comp L)) p.base
  let G : MvPolynomial (Fin d) F := MvPolynomial.aeval coord P
  have hGdeg : G.totalDegree ≤ r :=
    (mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one P coord hcoord_deg).trans hPdeg
  refine ⟨⟨G, hGdeg⟩, ?_⟩
  intro st
  have hpoint_sub : p.pointAt st - p.base = p.dirLinearMap st := by
    ext i
    simp [AffPlane.pointAt, AffPlane.dirLinearMap, Pi.sub_apply]
    ring
  have hcoord_eval : ∀ j : Fin 2,
      MvPolynomial.eval (p.pointAt st) (coord j) = st j := by
    intro j
    have hleft := congrFun (congrArg DFunLike.coe hL) st
    have hj := congrFun hleft j
    rw [affineLinearFormPoly_eval]
    rw [hpoint_sub]
    exact hj
  unfold G
  have hcomp := MvPolynomial.comp_aeval (R := F) coord (MvPolynomial.aeval (p.pointAt st))
  have hcalc :
      MvPolynomial.eval (p.pointAt st) ((MvPolynomial.aeval coord) P) =
        MvPolynomial.eval st P := by
    rw [← MvPolynomial.aeval_eq_eval]
    change (MvPolynomial.aeval (p.pointAt st)).comp (MvPolynomial.aeval coord) P =
      MvPolynomial.eval st P
    rw [hcomp]
    simp [hcoord_eval]
  exact hcalc

/-! ### Plane tables over the genuine plane set `S₂` -/

/-- Low-degree plane tables over the paper's genuine plane set `S₂`. -/
def RS97PlaneTableDegreeLE {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) (r : ℕ) : Prop :=
  ∀ p : RS97Plane F d, (T p).totalDegree ≤ r

/-- A global encoding restricts to a genuine-plane table entry. -/
def RS97Plane.restrictsTo {d r : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F)
    (p : RS97Plane F d) (g : RS97Encoding F d r) : Prop :=
  restrictsToPlane (g : MvPolynomial (Fin d) F) (p : AffPlane F d) (T p)

omit [Fintype F] [DecidableEq F] in
/-- Every low-degree genuine-plane table entry has at least one global label. -/
theorem RS97Plane.exists_restrictsTo {d r : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F}
    (hTdeg : RS97PlaneTableDegreeLE T r) (p : RS97Plane F d) :
    ∃ g : RS97Encoding F d r, p.restrictsTo T g :=
  exists_rs97Encoding_restrictsToPlane_of_indep p.property (hTdeg p)

/-- Low-degree plane tables over the geometric paper plane set `S₂`. -/
def RS97PlaneSetTableDegreeLE {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ) : Prop :=
  ∀ P : RS97PlaneSet F d, (T P).totalDegree ≤ r

/-- A global encoding restricts to a geometric-plane table entry in its chosen chart. -/
def RS97PlaneSet.restrictsTo {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (P : RS97PlaneSet F d) (g : RS97Encoding F d r) : Prop :=
  restrictsToPlane (g : MvPolynomial (Fin d) F) (P.chart : AffPlane F d) (T P)

/-- Every low-degree geometric-plane table entry has at least one global label. -/
theorem RS97PlaneSet.exists_restrictsTo {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : RS97PlaneSet F d) :
    ∃ g : RS97Encoding F d r, P.restrictsTo T g :=
  exists_rs97Encoding_restrictsToPlane_of_indep P.chart.property (hTdeg P)

omit [Fintype F] [DecidableEq F] in
/-- Extend a genuine-plane table to raw affine-plane charts by zero on degenerate charts. -/
def rs97PlaneTableAsRaw {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) :
    AffPlane F d → MvPolynomial (Fin 2) F := by
  classical
  exact fun p => if hp : p.Indep then T ⟨p, hp⟩ else 0

omit [Fintype F] [DecidableEq F] in
theorem rs97PlaneTableAsRaw_apply {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) (p : RS97Plane F d) :
    rs97PlaneTableAsRaw T (p : AffPlane F d) = T p := by
  simp [rs97PlaneTableAsRaw, p.property]

omit [Fintype F] [DecidableEq F] in
theorem RS97PlaneTableDegreeLE.asRaw {d r : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F}
    (hTdeg : RS97PlaneTableDegreeLE T r) :
    PlaneTableDegreeLE (rs97PlaneTableAsRaw T) r := by
  intro p
  unfold rs97PlaneTableAsRaw
  by_cases hp : p.Indep
  · simpa [hp] using hTdeg ⟨p, hp⟩
  · simp [hp]

/-- Extend a geometric-plane-set table to raw affine-plane charts by choosing
the unique point-set plane represented by a chart, and zero otherwise. -/
noncomputable def rs97PlaneSetTableAsRaw {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    AffPlane F d → MvPolynomial (Fin 2) F := by
  classical
  exact fun p =>
    if hp : ∃ P : RS97PlaneSet F d, (P.chart : AffPlane F d) = p then
      T (Classical.choose hp)
    else
      0

theorem rs97PlaneSetTableAsRaw_apply {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (P : RS97PlaneSet F d) :
    rs97PlaneSetTableAsRaw T (P.chart : AffPlane F d) = T P := by
  classical
  unfold rs97PlaneSetTableAsRaw
  let hp : ∃ Q : RS97PlaneSet F d, (Q.chart : AffPlane F d) =
      (P.chart : AffPlane F d) := ⟨P, rfl⟩
  rw [dite_eq_left hp]
  have hchart :
      ((Classical.choose hp).chart : AffPlane F d) = (P.chart : AffPlane F d) :=
    Classical.choose_spec hp
  have hQP : Classical.choose hp = P :=
    RS97PlaneSet.ext_of_chart_points_eq (congrArg AffPlane.points hchart)
  rw [hQP]

theorem RS97PlaneSetTableDegreeLE.asRaw {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    PlaneTableDegreeLE (rs97PlaneSetTableAsRaw T) r := by
  classical
  intro p
  unfold rs97PlaneSetTableAsRaw
  by_cases hp : ∃ P : RS97PlaneSet F d, (P.chart : AffPlane F d) = p
  · rw [dite_eq_left hp]
    exact hTdeg (Classical.choose hp)
  · simp [hp]

/-- Exact global consistency: one degree-`≤ r` encoding restricts to every plane table entry. -/
def globallyConsistent {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) : Prop :=
  ∃ g : RS97Encoding F d r, ∀ p : AffPlane F d, g.restrictsTo T p

/-- Conditional finite probability over a finite sample space represented by a predicate. -/
def conditionalEventProb {Ω : Type*} [Fintype Ω] (space event : Ω → Prop) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter (fun x : Ω => space x ∧ event x)).card : ℝ) /
      ((Finset.univ.filter space).card : ℝ)

/-! ### Finite-probability bookkeeping for the conditional plane-pair sampler -/

lemma conditionalEventProb_nonneg {Ω : Type*} [Fintype Ω]
    (space event : Ω → Prop) :
    0 ≤ conditionalEventProb space event := by
  classical
  unfold conditionalEventProb
  positivity

lemma conditionalEventProb_mono_on {Ω : Type*} [Fintype Ω]
    {space event event' : Ω → Prop}
    (h : ∀ x : Ω, space x → event x → event' x) :
    conditionalEventProb space event ≤ conditionalEventProb space event' := by
  classical
  unfold conditionalEventProb
  apply div_le_div_of_nonneg_right
  · exact_mod_cast Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, h x hx.1 hx.2⟩)
  · positivity

lemma conditionalEventProb_mono {Ω : Type*} [Fintype Ω]
    {space event event' : Ω → Prop}
    (h : ∀ x : Ω, event x → event' x) :
    conditionalEventProb space event ≤ conditionalEventProb space event' :=
  conditionalEventProb_mono_on (fun x _ hx => h x hx)

lemma conditionalEventProb_le_one {Ω : Type*} [Fintype Ω]
    (space event : Ω → Prop) :
    conditionalEventProb space event ≤ 1 := by
  classical
  unfold conditionalEventProb
  set A : Finset Ω := Finset.univ.filter (fun x : Ω => space x ∧ event x) with hA
  set B : Finset Ω := Finset.univ.filter space with hB
  change ((A.card : ℝ) / (B.card : ℝ) ≤ 1)
  have hcard : A.card ≤ B.card := by
    rw [hA, hB]
    exact Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1)
  by_cases hB0 : B.card = 0
  · have hA0 : A.card = 0 := Nat.eq_zero_of_le_zero (hcard.trans_eq hB0)
    rw [hA0, hB0]
    norm_num
  · have hden_pos_nat : 0 < B.card := Nat.pos_of_ne_zero hB0
    have hden_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hden_pos_nat
    rw [div_le_iff₀ hden_pos]
    nlinarith [show (A.card : ℝ) ≤ (B.card : ℝ) by exact_mod_cast hcard]

lemma conditionalEventProb_eq_eventProb_div
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (space event : Ω → Prop) :
    conditionalEventProb space event =
      eventProb (fun x : Ω => space x ∧ event x) / eventProb space := by
  classical
  let A : Finset Ω := Finset.univ.filter (fun x : Ω => space x ∧ event x)
  let S : Finset Ω := Finset.univ.filter space
  have hAprob : eventProb (fun x : Ω => space x ∧ event x) =
      (A.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have heq : (fun x : Ω => space x ∧ event x) = fun x : Ω => x ∈ A := by
      funext x
      simp [A]
    rw [heq]
    exact Probability.eventProb_mem_finset A
  have hSprob : eventProb space = (S.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have heq : space = fun x : Ω => x ∈ S := by
      funext x
      simp [S]
    rw [heq]
    exact Probability.eventProb_mem_finset S
  unfold conditionalEventProb
  change (A.card : ℝ) / (S.card : ℝ) =
    eventProb (fun x : Ω => space x ∧ event x) / eventProb space
  rw [hAprob, hSprob]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hN]

lemma eventProb_subtype_eq_conditionalEventProb
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (space event : Ω → Prop)
    [DecidablePred space] :
    eventProb (fun x : {x : Ω // space x} => event x.1) =
      conditionalEventProb space event := by
  classical
  let A : Finset Ω := Finset.univ.filter (fun x : Ω => space x ∧ event x)
  let Asub : Finset {x : Ω // space x} :=
    Finset.univ.filter (fun x : {x : Ω // space x} => event x.1)
  let S : Finset Ω := Finset.univ.filter space
  have hAprob : eventProb (fun x : Ω => space x ∧ event x) =
      (A.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have heq : (fun x : Ω => space x ∧ event x) = fun x : Ω => x ∈ A := by
      funext x
      simp [A]
    rw [heq]
    exact Probability.eventProb_mem_finset A
  have hSprob : eventProb space = (S.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have heq : space = fun x : Ω => x ∈ S := by
      funext x
      simp [S]
    rw [heq]
    exact Probability.eventProb_mem_finset S
  have hSubprob : eventProb (fun x : {x : Ω // space x} => event x.1) =
      (Asub.card : ℝ) / (Fintype.card {x : Ω // space x} : ℝ) := by
    have heq : (fun x : {x : Ω // space x} => event x.1) =
        fun x : {x : Ω // space x} => x ∈ Asub := by
      funext x
      simp [Asub]
    rw [heq]
    exact Probability.eventProb_mem_finset Asub
  have hcardA : A.card = Asub.card := by
    unfold A Asub
    rw [← Fintype.card_subtype (fun x : Ω => space x ∧ event x)]
    rw [← Fintype.card_subtype (fun x : {x : Ω // space x} => event x.1)]
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, by simpa using x.2.2⟩
        invFun := fun x => ⟨x.1.1, by exact ⟨x.1.2, x.2⟩⟩
        left_inv := by intro x; cases x; rfl
        right_inv := by intro x; cases x; rfl }
  have hcardS : S.card = Fintype.card {x : Ω // space x} := by
    unfold S
    rw [Fintype.card_subtype]
  rw [conditionalEventProb_eq_eventProb_div, hAprob, hSprob, hSubprob]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcardAR : (A.card : ℝ) = (Asub.card : ℝ) := by exact_mod_cast hcardA
  have hcardSR : (S.card : ℝ) = (Fintype.card {x : Ω // space x} : ℝ) := by
    exact_mod_cast hcardS
  rw [← hcardAR, ← hcardSR]
  field_simp [hN]

lemma conditionalEventProb_le_two_mul_of_eventProb_and_not_space_le_half
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {space event : Ω → Prop} {a : ℝ}
    (hevent : eventProb (fun x : Ω => space x ∧ event x) ≤ a)
    (hnot : eventProb (fun x : Ω => ¬ space x) ≤ 1 / 2) :
    conditionalEventProb space event ≤ 2 * a := by
  classical
  have hspace_lower : 1 / 2 ≤ eventProb space := by
    rw [Probability.eventProb_not_eq_one_sub space] at hnot
    linarith
  have hPA_nonneg : 0 ≤ eventProb (fun x : Ω => space x ∧ event x) :=
    Probability.eventProb_nonneg _
  have hSpos : 0 < eventProb space := by nlinarith
  calc
    conditionalEventProb space event
        = eventProb (fun x : Ω => space x ∧ event x) / eventProb space :=
          conditionalEventProb_eq_eventProb_div space event
    _ ≤ 2 * eventProb (fun x : Ω => space x ∧ event x) := by
          rw [div_le_iff₀ hSpos]
          nlinarith
    _ ≤ 2 * a := by nlinarith

lemma conditionalEventProb_le_eventProb_not_space_or_event
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (space event : Ω → Prop) :
    conditionalEventProb space event ≤ eventProb (fun x : Ω => ¬ space x ∨ event x) := by
  classical
  unfold conditionalEventProb
  set A := Finset.univ.filter (fun x : Ω => space x ∧ event x) with hA
  set S := Finset.univ.filter space with hS
  set D := Finset.univ.filter (fun x : Ω => ¬ space x) with hD
  set C := Finset.univ.filter (fun x : Ω => ¬ space x ∨ event x) with hC
  have hA_le_S : A.card ≤ S.card := by
    rw [hA, hS]
    exact Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1)
  have hS_add_D : S.card + D.card = Fintype.card Ω := by
    rw [hS, hD]
    simpa using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (p := space)
  have hD_add_A_le_C : D.card + A.card ≤ C.card := by
    have hdisj : Disjoint D A := by
      rw [Finset.disjoint_left]
      intro x hxD hxA
      rw [hD] at hxD
      rw [hA] at hxA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxD hxA
      exact hxD hxA.1
    have hsub : D ∪ A ⊆ C := by
      intro x hx
      rw [Finset.mem_union] at hx
      rw [hD] at hx
      rw [hA] at hx
      rw [hC]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with hDx | hAx
      · exact Or.inl hDx
      · exact Or.inr hAx.2
    have hcard_union : (D ∪ A).card = D.card + A.card := by
      rw [Finset.card_union_of_disjoint hdisj]
    rw [← hcard_union]
    exact Finset.card_le_card hsub
  have hprob :
      eventProb (fun x : Ω => ¬ space x ∨ event x) =
        (C.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hevent : (fun x : Ω => ¬ space x ∨ event x) = fun x : Ω => x ∈ C := by
      funext x
      rw [hC]
      simp
    rw [hevent]
    exact Probability.eventProb_mem_finset C
  rw [hprob]
  by_cases hS0 : S.card = 0
  · rw [hS0]
    norm_num
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hSpos_nat : 0 < S.card := Nat.pos_of_ne_zero hS0
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos_nat
    have hNpos_nat : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr inferInstance
    have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hNpos_nat
    rw [div_le_div_iff₀ hSpos hNpos]
    have hA_le_SR : (A.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hA_le_S
    have hS_add_DR : (S.card : ℝ) + (D.card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hS_add_D
    have hD_add_A_le_CR : (D.card : ℝ) + (A.card : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast hD_add_A_le_C
    nlinarith

lemma conditionalEventProb_ge_eventProb_sub_not_space
    {Ω : Type*} [Fintype Ω] (space event : Ω → Prop) :
    eventProb event - eventProb (fun x : Ω => ¬ space x) ≤
      conditionalEventProb space event := by
  classical
  unfold conditionalEventProb
  set A : Finset Ω := Finset.univ.filter (fun x : Ω => space x ∧ event x) with hA
  set S : Finset Ω := Finset.univ.filter space with hS
  set D : Finset Ω := Finset.univ.filter (fun x : Ω => ¬ space x) with hD
  set E : Finset Ω := Finset.univ.filter event with hE
  have hA_le_S : A.card ≤ S.card := by
    rw [hA, hS]
    exact Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1)
  have hE_le_A_add_D : E.card ≤ A.card + D.card := by
    have hsub : E ⊆ A ∪ D := by
      intro x hx
      rw [hE] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_union, hA, hD]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hspace : space x
      · exact Or.inl ⟨hspace, hx⟩
      · exact Or.inr hspace
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le A D)
  have hEprob : eventProb event = (E.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hevent : (fun x : Ω => event x) = fun x : Ω => x ∈ E := by
      funext x
      rw [hE]
      simp
    have hmem := Probability.eventProb_mem_finset E
    rw [← hevent] at hmem
    exact hmem
  have hDprob :
      eventProb (fun x : Ω => ¬ space x) =
        (D.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hnot : (fun x : Ω => ¬ space x) = fun x : Ω => x ∈ D := by
      funext x
      rw [hD]
      simp
    have hmem := Probability.eventProb_mem_finset D
    rw [← hnot] at hmem
    exact hmem
  rw [hEprob, hDprob]
  by_cases hS0 : S.card = 0
  · have hA0 : A.card = 0 := Nat.eq_zero_of_le_zero (hA_le_S.trans_eq hS0)
    rw [hA0, hS0]
    norm_num
    have hE_le_D : E.card ≤ D.card := by
      rw [hA0, zero_add] at hE_le_A_add_D
      exact hE_le_A_add_D
    have hE_le_DR : (E.card : ℝ) ≤ (D.card : ℝ) := by
      exact_mod_cast hE_le_D
    have hdiv :
        (E.card : ℝ) / (Fintype.card Ω : ℝ) ≤
          (D.card : ℝ) / (Fintype.card Ω : ℝ) :=
      div_le_div_of_nonneg_right hE_le_DR (Nat.cast_nonneg _)
    linarith
  · have hSpos_nat : 0 < S.card := Nat.pos_of_ne_zero hS0
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos_nat
    have hS_le_univ : S.card ≤ Fintype.card Ω := Finset.card_le_univ S
    have hNpos_nat : 0 < Fintype.card Ω := lt_of_lt_of_le hSpos_nat hS_le_univ
    have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hNpos_nat
    have hE_le_sumR : (E.card : ℝ) ≤ (A.card : ℝ) + (D.card : ℝ) := by
      exact_mod_cast hE_le_A_add_D
    have hEdiv :
        (E.card : ℝ) / (Fintype.card Ω : ℝ) ≤
          ((A.card : ℝ) + (D.card : ℝ)) / (Fintype.card Ω : ℝ) :=
      div_le_div_of_nonneg_right hE_le_sumR (le_of_lt hNpos)
    have hsplit :
        ((A.card : ℝ) + (D.card : ℝ)) / (Fintype.card Ω : ℝ) =
          (A.card : ℝ) / (Fintype.card Ω : ℝ) +
            (D.card : ℝ) / (Fintype.card Ω : ℝ) := by
      ring
    rw [hsplit] at hEdiv
    have hA_div_le :
        (A.card : ℝ) / (Fintype.card Ω : ℝ) ≤ (A.card : ℝ) / (S.card : ℝ) := by
      have hS_le_univR : (S.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast hS_le_univ
      rw [div_le_div_iff₀ hNpos hSpos]
      have hA_nonneg : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
      nlinarith
    linarith

lemma conditionalEventProb_or_le {Ω : Type*} [Fintype Ω]
    (space event event' : Ω → Prop) :
    conditionalEventProb space (fun x : Ω => event x ∨ event' x) ≤
      conditionalEventProb space event + conditionalEventProb space event' := by
  classical
  unfold conditionalEventProb
  have hsub :
      Finset.univ.filter (fun x : Ω => space x ∧ (event x ∨ event' x)) ⊆
        (Finset.univ.filter (fun x : Ω => space x ∧ event x)) ∪
          (Finset.univ.filter (fun x : Ω => space x ∧ event' x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    rcases hx with ⟨hspace, he | he'⟩
    · exact Or.inl ⟨hspace, he⟩
    · exact Or.inr ⟨hspace, he'⟩
  have hcard :
      (Finset.univ.filter (fun x : Ω => space x ∧ (event x ∨ event' x))).card ≤
        (Finset.univ.filter (fun x : Ω => space x ∧ event x)).card +
          (Finset.univ.filter (fun x : Ω => space x ∧ event' x)).card := by
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR :
      ((Finset.univ.filter (fun x : Ω => space x ∧ (event x ∨ event' x))).card :
          ℝ) ≤
        ((Finset.univ.filter (fun x : Ω => space x ∧ event x)).card : ℝ) +
          ((Finset.univ.filter (fun x : Ω => space x ∧ event' x)).card : ℝ) := by
    exact_mod_cast hcard
  by_cases hD0 : (Finset.univ.filter space).card = 0
  · rw [hD0]
    norm_num
  · have hDpos_nat : 0 < (Finset.univ.filter space).card := Nat.pos_of_ne_zero hD0
    have hDpos : (0 : ℝ) < ((Finset.univ.filter space).card : ℝ) := by
      exact_mod_cast hDpos_nat
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by simpa using hcardR) (le_of_lt hDpos)

/-- Finite union bound for conditional probabilities over a predicate sample space. -/
lemma conditionalEventProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (space : Ω → Prop) (event : ι → Ω → Prop) :
    conditionalEventProb space (fun x : Ω => ∃ i : ι, event i x) ≤
      ∑ i : ι, conditionalEventProb space (event i) := by
  classical
  unfold conditionalEventProb
  have hpoint : ∀ x : Ω,
      (if space x ∧ (fun x : Ω => ∃ i : ι, event i x) x then (1 : ℝ) else 0) ≤
        ∑ i : ι, if space x ∧ event i x then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : space x ∧ (fun x : Ω => ∃ i : ι, event i x) x
    · rcases hx with ⟨hspace, hex⟩
      rcases hex with ⟨i, hi⟩
      have hsingle :
          (1 : ℝ) ≤ ∑ i : ι, if space x ∧ event i x then (1 : ℝ) else 0 := by
        have hterm := Finset.single_le_sum
          (s := (Finset.univ : Finset ι))
          (f := fun j : ι => if space x ∧ event j x then (1 : ℝ) else 0)
          (by
            intro j _hj
            by_cases hj : space x ∧ event j x <;> simp [hj])
          (Finset.mem_univ i)
        change (if space x ∧ event i x then (1 : ℝ) else 0) ≤
          ∑ i : ι, if space x ∧ event i x then (1 : ℝ) else 0 at hterm
        have hif : (if space x ∧ event i x then (1 : ℝ) else 0) = 1 := by
          simp [hspace, hi]
        rw [hif] at hterm
        exact hterm
      have hif :
          (if space x ∧ (fun x : Ω => ∃ i : ι, event i x) x then (1 : ℝ) else 0) =
            1 :=
        ite_eq_left ⟨hspace, ⟨i, hi⟩⟩
      rw [hif]
      exact hsingle
    · have hzero :
          (∑ i : ι, if space x ∧ event i x then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _hi
        have hi : ¬ (space x ∧ event i x) := by
          intro hxi
          exact hx ⟨hxi.1, i, hxi.2⟩
        simp [hi]
      simp [hx, hzero]
  have hsum :
      (∑ x : Ω,
        if space x ∧ (fun x : Ω => ∃ i : ι, event i x) x then (1 : ℝ) else 0) ≤
        ∑ x : Ω, ∑ i : ι, if space x ∧ event i x then (1 : ℝ) else 0 := by
    exact Finset.sum_le_sum fun x _hx => hpoint x
  have hcardR :
      ((Finset.univ.filter
        (fun x : Ω => space x ∧ (fun x : Ω => ∃ i : ι, event i x) x)).card :
          ℝ) ≤
        ∑ i : ι,
          ((Finset.univ.filter (fun x : Ω => space x ∧ event i x)).card : ℝ) := by
    calc
      ((Finset.univ.filter
        (fun x : Ω => space x ∧ (fun x : Ω => ∃ i : ι, event i x) x)).card :
          ℝ)
          = ∑ x : Ω,
              if space x ∧ (fun x : Ω => ∃ i : ι, event i x) x then (1 : ℝ)
              else 0 := by
            rw [Finset.card_filter]
            norm_num
      _ ≤ ∑ x : Ω, ∑ i : ι, if space x ∧ event i x then (1 : ℝ) else 0 := hsum
      _ = ∑ i : ι,
          ((Finset.univ.filter (fun x : Ω => space x ∧ event i x)).card : ℝ) := by
            rw [Finset.sum_comm]
            congr
            ext i
            rw [Finset.card_filter]
            norm_num
  by_cases hD0 : (Finset.univ.filter space).card = 0
  · simp [hD0]
  · have hDpos_nat : 0 < (Finset.univ.filter space).card := Nat.pos_of_ne_zero hD0
    have hDpos : (0 : ℝ) < ((Finset.univ.filter space).card : ℝ) := by
      exact_mod_cast hDpos_nat
    have hmain :
        ((Finset.univ.filter
          (fun x : Ω => space x ∧ (fun x : Ω => ∃ i : ι, event i x) x)).card :
            ℝ) /
            ((Finset.univ.filter space).card : ℝ)
            ≤ (∑ i : ι,
                ((Finset.univ.filter (fun x : Ω => space x ∧ event i x)).card : ℝ)) /
                ((Finset.univ.filter space).card : ℝ) :=
      div_le_div_of_nonneg_right hcardR (le_of_lt hDpos)
    rw [Finset.sum_div] at hmain
    simpa using hmain

lemma conditionalEventProb_exists_eq_sum_of_unique {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (space : Ω → Prop) (event : ι → Ω → Prop)
    (huniq : ∀ x : Ω, space x → ∀ i j : ι, event i x → event j x → i = j) :
    conditionalEventProb space (fun x : Ω => ∃ i : ι, event i x) =
      ∑ i : ι, conditionalEventProb space (event i) := by
  classical
  unfold conditionalEventProb
  rw [← Finset.sum_div]
  have hnum :
      ((Finset.univ.filter
        (fun x : Ω => space x ∧ (fun x : Ω => ∃ i : ι, event i x) x)).card :
          ℝ) =
        ∑ i : ι,
          ((Finset.univ.filter (fun x : Ω => space x ∧ event i x)).card : ℝ) := by
    calc
      ((Finset.univ.filter
          (fun x : Ω => space x ∧ (fun x : Ω => ∃ i : ι, event i x) x)).card :
            ℝ)
          = ∑ x : Ω,
              if space x ∧ (fun x : Ω => ∃ i : ι, event i x) x then (1 : ℝ)
              else 0 := by
            rw [Finset.card_filter]
            norm_num
      _ = ∑ x : Ω,
            ((Finset.univ.filter (fun i : ι => space x ∧ event i x)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _hx
        by_cases hspace : space x
        · by_cases hex : ∃ i : ι, event i x
          · rcases hex with ⟨i, hi⟩
            have hfilter :
                Finset.univ.filter (fun j : ι => space x ∧ event j x) = {i} := by
              ext j
              by_cases hji : j = i
              · subst hji
                simp [hspace, hi]
              · have hnot : ¬ event j x := by
                  intro hjx
                  exact hji (huniq x hspace j i hjx hi)
                simp [hspace, hnot, hji]
            have hex' : ∃ i : ι, event i x := ⟨i, hi⟩
            rw [hfilter]
            simp [hspace, hex']
          · have hfilter :
                Finset.univ.filter (fun j : ι => space x ∧ event j x) = ∅ := by
              ext j
              have hnot : ¬ event j x := by
                intro hjx
                exact hex ⟨j, hjx⟩
              simp [hspace, hnot]
            rw [hfilter]
            simp [hspace, hex]
        · have hfilter :
              Finset.univ.filter (fun j : ι => space x ∧ event j x) = ∅ := by
            ext j
            simp [hspace]
          simp [hspace]
      _ = ∑ x : Ω, ∑ i : ι, if space x ∧ event i x then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _hx
        rw [Finset.card_filter]
        norm_num
      _ = ∑ i : ι,
            ((Finset.univ.filter (fun x : Ω => space x ∧ event i x)).card : ℝ) := by
        rw [Finset.sum_comm]
        congr
        ext i
        rw [Finset.card_filter]
        norm_num
  simpa using congrArg (fun a : ℝ => a / ((Finset.univ.filter space).card : ℝ)) hnum

lemma conditionalEventProb_and_not_add_le_of_imp {Ω : Type*} [Fintype Ω]
    {space event marker : Ω → Prop}
    (hmarker : ∀ x : Ω, space x → marker x → event x) :
    conditionalEventProb space (fun x : Ω => event x ∧ ¬ marker x) +
        conditionalEventProb space marker ≤ conditionalEventProb space event := by
  classical
  unfold conditionalEventProb
  have hsub :
      (Finset.univ.filter (fun x : Ω => space x ∧ (event x ∧ ¬ marker x))) ∪
          (Finset.univ.filter (fun x : Ω => space x ∧ marker x)) ⊆
        Finset.univ.filter (fun x : Ω => space x ∧ event x) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨hspace, he, _⟩ | ⟨hspace, hmark⟩
    · exact ⟨hspace, he⟩
    · exact ⟨hspace, hmarker x hspace hmark⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : Ω => space x ∧ (event x ∧ ¬ marker x)))
      (Finset.univ.filter (fun x : Ω => space x ∧ marker x)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hx.2.2 hy.2
  have hcard_union :
      ((Finset.univ.filter (fun x : Ω => space x ∧ (event x ∧ ¬ marker x))) ∪
          (Finset.univ.filter (fun x : Ω => space x ∧ marker x))).card =
        (Finset.univ.filter (fun x : Ω => space x ∧ (event x ∧ ¬ marker x))).card +
          (Finset.univ.filter (fun x : Ω => space x ∧ marker x)).card := by
    exact Finset.card_union_eq_card_add_card.mpr hdisj
  have hcard :
      (Finset.univ.filter (fun x : Ω => space x ∧ (event x ∧ ¬ marker x))).card +
          (Finset.univ.filter (fun x : Ω => space x ∧ marker x)).card ≤
        (Finset.univ.filter (fun x : Ω => space x ∧ event x)).card := by
    rw [← hcard_union]
    exact Finset.card_le_card hsub
  have hcardR :
      ((Finset.univ.filter (fun x : Ω => space x ∧ (event x ∧ ¬ marker x))).card :
          ℝ) +
          ((Finset.univ.filter (fun x : Ω => space x ∧ marker x)).card : ℝ) ≤
        ((Finset.univ.filter (fun x : Ω => space x ∧ event x)).card : ℝ) := by
    exact_mod_cast hcard
  by_cases hD0 : (Finset.univ.filter space).card = 0
  · rw [hD0]
    norm_num
  · have hDpos_nat : 0 < (Finset.univ.filter space).card := Nat.pos_of_ne_zero hD0
    have hDpos : (0 : ℝ) < ((Finset.univ.filter space).card : ℝ) := by
      exact_mod_cast hDpos_nat
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by simpa using hcardR) (le_of_lt hDpos)

lemma conditionalEventProb_and_not_add_eq_of_imp {Ω : Type*} [Fintype Ω]
    {space event marker : Ω → Prop}
    (hmarker : ∀ x : Ω, space x → marker x → event x) :
    conditionalEventProb space (fun x : Ω => event x ∧ ¬ marker x) +
        conditionalEventProb space marker = conditionalEventProb space event := by
  refine le_antisymm (conditionalEventProb_and_not_add_le_of_imp hmarker) ?_
  refine (conditionalEventProb_mono
    (event' := fun x : Ω => (event x ∧ ¬ marker x) ∨ marker x) ?_).trans ?_
  · intro x hx
    by_cases hmark : marker x
    · exact Or.inr hmark
    · exact Or.inl ⟨hx, hmark⟩
  · exact conditionalEventProb_or_le space (fun x : Ω => event x ∧ ¬ marker x) marker

lemma conditionalEventProb_eq_one_of_space_imp_event {Ω : Type*} [Fintype Ω]
    {space event : Ω → Prop}
    (hspace : ∃ x : Ω, space x)
    (hsub : ∀ x : Ω, space x → event x) :
    conditionalEventProb space event = 1 := by
  classical
  unfold conditionalEventProb
  have hfilter :
      (Finset.univ.filter (fun x : Ω => space x ∧ event x)) =
        Finset.univ.filter space := by
    ext x
    by_cases hx : space x
    · simp [hx, hsub x hx]
    · simp [hx]
  have hnonempty : (Finset.univ.filter space).Nonempty := by
    obtain ⟨x, hx⟩ := hspace
    exact ⟨x, by simp [hx]⟩
  have hcard_pos : 0 < (Finset.univ.filter space).card := Finset.card_pos.mpr hnonempty
  have hden_ne : ((Finset.univ.filter space).card : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hcard_pos)
  rw [hfilter, div_self hden_ne]

lemma conditionalEventProb_eq_zero_of_space_imp_not_event {Ω : Type*} [Fintype Ω]
    {space event : Ω → Prop}
    (h : ∀ x : Ω, space x → ¬ event x) :
    conditionalEventProb space event = 0 := by
  classical
  unfold conditionalEventProb
  have hfilter :
      (Finset.univ.filter (fun x : Ω => space x ∧ event x)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact False.elim (h x hx.1 hx.2)
    · intro hx
      simp at hx
  rw [hfilter]
  simp

/-- `ℓ` is exactly the line of intersection of two affine planes. -/
def AffPlane.lineIntersection {d : ℕ}
    (p q : AffPlane F d) (ℓ : AffLine F d) : Prop :=
  ℓ.Nondegenerate ∧ ∀ x : Fin d → F, ℓ.mem x ↔ p.mem x ∧ q.mem x

/-- The RS97 sample space `P`: ordered pairs of planes intersecting in a line. -/
def AffPlane.intersectByLine {d : ℕ} (p q : AffPlane F d) : Prop :=
  ∃ ℓ : AffLine F d, p.lineIntersection q ℓ

/-- The plane-vs-plane test accepts a sampled pair when the two tables agree on
their common line. -/
def planePairAccepts {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (pq : AffPlane F d × AffPlane F d) : Prop :=
  ∃ ℓ : AffLine F d,
    pq.1.lineIntersection pq.2 ℓ ∧ planesAgreeOnInter (T pq.1) (T pq.2) pq.1 pq.2

/--
The concrete RS97 plane-consistency graph edge relation.

Pairs outside the sampled line-intersection space are graph edges by default;
sampled pairs are edges exactly when the plane-vs-plane test accepts.
-/
def planePairGraphEdge {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (p q : AffPlane F d) : Prop :=
  p = q ∨ ¬ p.intersectByLine q ∨ planePairAccepts T (p, q)

/--
Raw-chart graph whose non-edges have genuine endpoint planes.  On independent
charts it agrees with `planePairGraphEdge`; pairs with a non-independent chart are
edges by definition, so every non-edge has independent endpoints without a separate
hypothesis.
-/
def genuineEndpointPlanePairGraphEdge {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (p q : AffPlane F d) : Prop :=
  ¬ p.Indep ∨ ¬ q.Indep ∨ planePairGraphEdge T p q

omit [Fintype F] [DecidableEq F] in
theorem planePairGraphEdge_of_genuineEndpointPlanePairGraphEdge_of_indep {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (hp : p.Indep) (hq : q.Indep)
    (h : genuineEndpointPlanePairGraphEdge T p q) :
    planePairGraphEdge T p q := by
  rcases h with hpbad | hqbad | hedge
  · exact False.elim (hpbad hp)
  · exact False.elim (hqbad hq)
  · exact hedge

omit [Fintype F] [DecidableEq F] in
theorem planePairGraphEdge_refl {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (p : AffPlane F d) :
    planePairGraphEdge T p p := by
  exact Or.inl rfl

omit [Fintype F] [DecidableEq F] in
theorem planePairGraphEdge_of_not_intersectByLine {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (h : ¬ p.intersectByLine q) :
    planePairGraphEdge T p q := by
  exact Or.inr (Or.inl h)

omit [Fintype F] [DecidableEq F] in
theorem planePairGraphEdge_of_planePairAccepts {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (h : planePairAccepts T (p, q)) :
    planePairGraphEdge T p q := by
  exact Or.inr (Or.inr h)

omit [Fintype F] [DecidableEq F] in
/--
A graph non-edge is exactly a distinct sampled pair on which the
plane-vs-plane test rejects.  This is the first reduction in Claim 3's proof.
-/
theorem not_planePairGraphEdge_iff {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d} :
    ¬ planePairGraphEdge T p q ↔
      p ≠ q ∧ p.intersectByLine q ∧ ¬ planePairAccepts T (p, q) := by
  constructor
  · intro h
    have hpq : p ≠ q := by
      intro hpq
      exact h (Or.inl hpq)
    have hinter : p.intersectByLine q := by
      by_contra hnot
      exact h (Or.inr (Or.inl hnot))
    have hreject : ¬ planePairAccepts T (p, q) := by
      intro haccept
      exact h (Or.inr (Or.inr haccept))
    exact ⟨hpq, hinter, hreject⟩
  · rintro ⟨hpq, hinter, hreject⟩ h
    rcases h with hEq | hDefault | haccept
    · exact hpq hEq
    · exact hDefault hinter
    · exact hreject haccept

omit [Fintype F] [DecidableEq F] in
theorem not_planePairGraphEdge_intersectByLine {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (h : ¬ planePairGraphEdge T p q) :
    p.intersectByLine q :=
  (not_planePairGraphEdge_iff.mp h).2.1

omit [Fintype F] [DecidableEq F] in
theorem not_planePairGraphEdge_not_planePairAccepts {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (h : ¬ planePairGraphEdge T p q) :
    ¬ planePairAccepts T (p, q) :=
  (not_planePairGraphEdge_iff.mp h).2.2

omit [Fintype F] [DecidableEq F] in
/--
On a distinct sampled pair, being a graph edge is the same as accepting the
plane-vs-plane test.
-/
theorem planePairAccepts_of_planePairGraphEdge_of_ne_of_intersectByLine {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (hedge : planePairGraphEdge T p q) (hne : p ≠ q) (hinter : p.intersectByLine q) :
    planePairAccepts T (p, q) := by
  rcases hedge with hEq | hDefault | haccept
  · exact False.elim (hne hEq)
  · exact False.elim (hDefault hinter)
  · exact haccept

omit [Fintype F] [DecidableEq F] in
/--
If a sampled line-intersecting plane pair does not accept, its two plane entries
do not agree on that intersection.
-/
theorem not_planesAgreeOnInter_of_not_planePairAccepts {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q : AffPlane F d} {ℓ : AffLine F d}
    (hline : p.lineIntersection q ℓ) (hnot : ¬ planePairAccepts T (p, q)) :
    ¬ planesAgreeOnInter (T p) (T q) p q := by
  intro hagree
  exact hnot ⟨ℓ, hline, hagree⟩

theorem PlaneTableDegreeLE.twoLineAgreementProb_le_of_not_planePairAccepts {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairAccepts T (p, q)) :
    twoLineAgreementProb (T p) (T q) ℓp ℓq ≤ (r : ℝ) / (Fintype.card F : ℝ) :=
  hT.twoLineAgreementProb_le_of_not_planesAgreeOnInter hcharts
    (not_planesAgreeOnInter_of_not_planePairAccepts hline hnot)

theorem PlaneTableDegreeLE.twoLineAgreeSet_card_le_of_not_planePairAccepts {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairAccepts T (p, q)) :
    (twoLineAgreeSet (T p) (T q) ℓp ℓq).card ≤ r :=
  hT.twoLineAgreeSet_card_le_of_not_planesAgreeOnInter hcharts
    (not_planesAgreeOnInter_of_not_planePairAccepts hline hnot)

theorem PlaneTableDegreeLE.twoLineDisagreeSet_card_ge_of_not_planePairAccepts {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairAccepts T (p, q)) :
    Fintype.card F - r ≤ (twoLineDisagreeSet (T p) (T q) ℓp ℓq).card :=
  hT.twoLineDisagreeSet_card_ge_of_not_planesAgreeOnInter hcharts
    (not_planesAgreeOnInter_of_not_planePairAccepts hline hnot)

theorem PlaneTableDegreeLE.twoLineAgreementProb_le_of_not_planePairGraphEdge {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    twoLineAgreementProb (T p) (T q) ℓp ℓq ≤ (r : ℝ) / (Fintype.card F : ℝ) :=
  hT.twoLineAgreementProb_le_of_not_planePairAccepts hline hcharts
    (not_planePairGraphEdge_not_planePairAccepts hnot)

theorem PlaneTableDegreeLE.twoLineAgreeSet_card_le_of_not_planePairGraphEdge {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    (twoLineAgreeSet (T p) (T q) ℓp ℓq).card ≤ r :=
  hT.twoLineAgreeSet_card_le_of_not_planePairAccepts hline hcharts
    (not_planePairGraphEdge_not_planePairAccepts hnot)

theorem PlaneTableDegreeLE.twoLineDisagreeSet_card_ge_of_not_planePairGraphEdge {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    Fintype.card F - r ≤ (twoLineDisagreeSet (T p) (T q) ℓp ℓq).card :=
  hT.twoLineDisagreeSet_card_ge_of_not_planePairAccepts hline hcharts
    (not_planePairGraphEdge_not_planePairAccepts hnot)

omit [Fintype F] [DecidableEq F] in
/--
If a third plane is consistent with both endpoint planes, then the endpoint
table values agree at every point all three planes share.
-/
theorem planesAgreeOnInter_common_neighbor_shared_eval_eq {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {x : Fin d → F}
    {sp sq sw : Fin 2 → F}
    (hpw : planesAgreeOnInter (T p) (T w) p w)
    (hwq : planesAgreeOnInter (T w) (T q) w q)
    (hsp : p.pointAt sp = x) (hsq : q.pointAt sq = x) (hsw : w.pointAt sw = x) :
    MvPolynomial.eval sp (T p) = MvPolynomial.eval sq (T q) :=
  (hpw x sp sw hsp hsw).trans (hwq x sw sq hsw hsq)

omit [Fintype F] [DecidableEq F] in
/--
Claim 3 local contradiction: a third plane cannot be connected to both endpoint
planes at a point where the endpoint table values already disagree.
-/
theorem not_both_planesAgreeOnInter_of_endpoint_disagree_at_common_point {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {x : Fin d → F}
    {sp sq sw : Fin 2 → F}
    (hsp : p.pointAt sp = x) (hsq : q.pointAt sq = x) (hsw : w.pointAt sw = x)
    (hdis : MvPolynomial.eval sp (T p) ≠ MvPolynomial.eval sq (T q)) :
    ¬ (planesAgreeOnInter (T p) (T w) p w ∧
      planesAgreeOnInter (T w) (T q) w q) := by
  intro hboth
  exact hdis
    (planesAgreeOnInter_common_neighbor_shared_eval_eq hboth.1 hboth.2 hsp hsq hsw)

omit [Fintype F] [DecidableEq F] in
/--
Plane-pair form of the same Claim 3 contradiction: if `w` contains a
disagreement point of the endpoint pair, it cannot be a common neighbour in the
plane-vs-plane consistency graph.
-/
theorem not_both_planePairAccepts_of_endpoint_disagree_at_common_point {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {x : Fin d → F}
    {sp sq sw : Fin 2 → F}
    (hsp : p.pointAt sp = x) (hsq : q.pointAt sq = x) (hsw : w.pointAt sw = x)
    (hdis : MvPolynomial.eval sp (T p) ≠ MvPolynomial.eval sq (T q)) :
    ¬ (planePairAccepts T (p, w) ∧ planePairAccepts T (w, q)) := by
  intro hboth
  rcases hboth.1 with ⟨_ℓpw, _hpwLine, hpw⟩
  rcases hboth.2 with ⟨_ℓwq, _hwqLine, hwq⟩
  exact not_both_planesAgreeOnInter_of_endpoint_disagree_at_common_point hsp hsq hsw hdis
    ⟨hpw, hwq⟩

/--
If the third plane contains a parameter from the endpoint disagreement set
`ℓ'`, then it cannot be connected to both endpoint planes.
-/
theorem not_both_planePairAccepts_of_mem_twoLineDisagreeSet {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    {t : F} {sw : Fin 2 → F}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (ht : t ∈ twoLineDisagreeSet (T p) (T q) ℓp ℓq)
    (hsw : w.pointAt sw = p.pointAt (ℓp.pointAt t)) :
    ¬ (planePairAccepts T (p, w) ∧ planePairAccepts T (w, q)) := by
  have hdis : MvPolynomial.eval (ℓp.pointAt t) (T p) ≠
      MvPolynomial.eval (ℓq.pointAt t) (T q) := by
    simpa [twoLineDisagreeSet] using ht
  exact not_both_planePairAccepts_of_endpoint_disagree_at_common_point
    (T := T) (p := p) (q := q) (w := w)
    (x := p.pointAt (ℓp.pointAt t)) (sp := ℓp.pointAt t) (sq := ℓq.pointAt t)
    (sw := sw) rfl (hcharts.samePoint t).symm hsw hdis

/--
Contrapositive form used by the incidence count: a common neighbour that meets
the endpoint intersection line at parameter `t` cannot have `t ∈ ℓ'`.
-/
theorem not_mem_twoLineDisagreeSet_of_common_neighbor {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    {t : F} {sw : Fin 2 → F}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hsw : w.pointAt sw = p.pointAt (ℓp.pointAt t))
    (hpw : planePairAccepts T (p, w)) (hwq : planePairAccepts T (w, q)) :
    t ∉ twoLineDisagreeSet (T p) (T q) ℓp ℓq := by
  intro ht
  exact not_both_planePairAccepts_of_mem_twoLineDisagreeSet hcharts ht hsw ⟨hpw, hwq⟩

/--
The third plane meets the endpoint disagreement set `ℓ'` if it contains one of
the ambient points corresponding to a disagreement parameter.
-/
def planeMeetsTwoLineDisagreeSet {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (p q : AffPlane F d) (ℓp ℓq : AffLine F 2) (w : AffPlane F d) : Prop :=
  ∃ t : F,
    t ∈ twoLineDisagreeSet (T p) (T q) ℓp ℓq ∧
      w.mem (p.pointAt (ℓp.pointAt t))

/-- The third plane contains a point of the endpoint intersection chart. -/
def planeMeetsIntersectionChart {d : ℕ}
    (p : AffPlane F d) (ℓp : AffLine F 2) (w : AffPlane F d) : Prop :=
  ∃ t : F, w.mem (p.pointAt (ℓp.pointAt t))

omit [Fintype F] [DecidableEq F] in
/--
Aligned coordinate charts parametrize exactly the ambient intersection line.
This is the formal version of the paper's move between the line
`ℓ = p₁ ∩ p₂` and its coordinate descriptions inside the endpoint planes.
-/
theorem IntersectionLineCharts.left_image_iff_lineIntersection {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ)
    (x : Fin d → F) :
    (∃ t : F, p.pointAt (ℓp.pointAt t) = x) ↔ ℓ.mem x := by
  constructor
  · rintro ⟨t, ht⟩
    have hp : p.mem x := ⟨ℓp.pointAt t, ht⟩
    have hq : q.mem x := ⟨ℓq.pointAt t, (hcharts.samePoint t).symm.trans ht⟩
    exact (hline.2 x).mpr ⟨hp, hq⟩
  · intro hx
    obtain ⟨hp, hq⟩ := (hline.2 x).mp hx
    obtain ⟨st, hst⟩ := hp
    obtain ⟨su, hsu⟩ := hq
    obtain ⟨t, htp, _htq⟩ := hcharts.covers x st su hst hsu
    exact ⟨t, by rw [htp, hst]⟩

omit [Fintype F] [DecidableEq F] in
/--
The right endpoint chart also parametrizes exactly the same ambient
intersection line.
-/
theorem IntersectionLineCharts.right_image_iff_lineIntersection {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ)
    (x : Fin d → F) :
    (∃ t : F, q.pointAt (ℓq.pointAt t) = x) ↔ ℓ.mem x := by
  constructor
  · rintro ⟨t, ht⟩
    have hp : p.mem x := ⟨ℓp.pointAt t, (hcharts.samePoint t).trans ht⟩
    have hq : q.mem x := ⟨ℓq.pointAt t, ht⟩
    exact (hline.2 x).mpr ⟨hp, hq⟩
  · intro hx
    obtain ⟨hp, hq⟩ := (hline.2 x).mp hx
    obtain ⟨st, hst⟩ := hp
    obtain ⟨su, hsu⟩ := hq
    obtain ⟨t, _htp, htq⟩ := hcharts.covers x st su hst hsu
    exact ⟨t, by rw [htq, hsu]⟩

omit [Fintype F] [DecidableEq F] in
/--
An aligned left coordinate chart for a genuine ambient intersection line is
itself nondegenerate.
-/
theorem IntersectionLineCharts.left_nondegenerate_of_lineIntersection {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ) :
    ℓp.Nondegenerate := by
  by_contra hdeg
  have hdir_zero : ∀ i : Fin 2, ℓp.dir i = 0 := by
    intro i
    by_contra hi
    exact hdeg ⟨i, hi⟩
  have hconst : ∀ t : F, ℓp.pointAt t = ℓp.pointAt 0 := by
    intro t
    funext i
    simp [AffLine.pointAt, hdir_zero i]
  have hx0 : ℓ.mem (ℓ.pointAt 0) := ⟨0, rfl⟩
  have hx1 : ℓ.mem (ℓ.pointAt 1) := ⟨1, rfl⟩
  obtain ⟨t0, ht0⟩ := (hcharts.left_image_iff_lineIntersection hline (ℓ.pointAt 0)).mpr hx0
  obtain ⟨t1, ht1⟩ := (hcharts.left_image_iff_lineIntersection hline (ℓ.pointAt 1)).mpr hx1
  have hpoints : ℓ.pointAt 0 = ℓ.pointAt 1 := by
    rw [← ht0, ← ht1, hconst t0, hconst t1]
  exact zero_ne_one ((ℓ.pointAt_injective_of_nondegenerate hline.1) hpoints)

omit [Fintype F] [DecidableEq F] in
/--
An aligned right coordinate chart for a genuine ambient intersection line is
itself nondegenerate.
-/
theorem IntersectionLineCharts.right_nondegenerate_of_lineIntersection {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ) :
    ℓq.Nondegenerate := by
  by_contra hdeg
  have hdir_zero : ∀ i : Fin 2, ℓq.dir i = 0 := by
    intro i
    by_contra hi
    exact hdeg ⟨i, hi⟩
  have hconst : ∀ t : F, ℓq.pointAt t = ℓq.pointAt 0 := by
    intro t
    funext i
    simp [AffLine.pointAt, hdir_zero i]
  have hx0 : ℓ.mem (ℓ.pointAt 0) := ⟨0, rfl⟩
  have hx1 : ℓ.mem (ℓ.pointAt 1) := ⟨1, rfl⟩
  obtain ⟨t0, ht0⟩ := (hcharts.right_image_iff_lineIntersection hline (ℓ.pointAt 0)).mpr hx0
  obtain ⟨t1, ht1⟩ := (hcharts.right_image_iff_lineIntersection hline (ℓ.pointAt 1)).mpr hx1
  have hpoints : ℓ.pointAt 0 = ℓ.pointAt 1 := by
    rw [← ht0, ← ht1, hconst t0, hconst t1]
  exact zero_ne_one ((ℓ.pointAt_injective_of_nondegenerate hline.1) hpoints)

omit [Fintype F] [DecidableEq F] in
/--
Meeting the endpoint coordinate chart is the same as meeting the ambient
intersection line.  This is the incidence form needed for the Claim 3
`p₃`-misses-`ℓ` estimate.
-/
theorem planeMeetsIntersectionChart_iff_exists_line_mem {d : ℕ}
    {p q w : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ) :
    planeMeetsIntersectionChart p ℓp w ↔ ∃ x : Fin d → F, ℓ.mem x ∧ w.mem x := by
  constructor
  · rintro ⟨t, hw⟩
    exact ⟨p.pointAt (ℓp.pointAt t),
      (hcharts.left_image_iff_lineIntersection hline _).mp ⟨t, rfl⟩, hw⟩
  · rintro ⟨x, hxℓ, hxw⟩
    obtain ⟨t, ht⟩ := (hcharts.left_image_iff_lineIntersection hline x).mpr hxℓ
    exact ⟨t, by rwa [ht]⟩

omit [Fintype F] [DecidableEq F] in
/--
The same miss/meet event written directly in ambient line parameters.
-/
theorem planeMeetsIntersectionChart_iff_exists_line_point_mem {d : ℕ}
    {p q w : AffPlane F d} {ℓ : AffLine F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ) :
    planeMeetsIntersectionChart p ℓp w ↔ ∃ t : F, w.mem (ℓ.pointAt t) := by
  rw [planeMeetsIntersectionChart_iff_exists_line_mem hcharts hline]
  constructor
  · rintro ⟨x, ⟨t, ht⟩, hxw⟩
    exact ⟨t, by rwa [ht]⟩
  · rintro ⟨t, ht⟩
    exact ⟨ℓ.pointAt t, ⟨t, rfl⟩, ht⟩

/-- The third plane meets the small endpoint agreement set on the intersection chart. -/
def planeMeetsTwoLineAgreeSet {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (p q : AffPlane F d) (ℓp ℓq : AffLine F 2) (w : AffPlane F d) : Prop :=
  ∃ t : F,
    t ∈ twoLineAgreeSet (T p) (T q) ℓp ℓq ∧
      w.mem (p.pointAt (ℓp.pointAt t))

/-! #### Concrete `F³` point-incidence bounds for Claim 3 -/

/-- Parameters for a plane through a fixed point: two directions and the
coordinates of the point in those directions. -/
abbrev PlaneThroughPointParam (F : Type*) :=
  (Fin 3 → F) × (Fin 3 → F) × (Fin 2 → F)

/-- The plane with given directions passing through `x` at parameters `st`. -/
def affPlaneThroughPointParam (x : Fin 3 → F) (data : PlaneThroughPointParam F) :
    AffPlane F 3 where
  base := fun i => x i - data.2.2 0 * data.1 i - data.2.2 1 * data.2.1 i
  dir1 := data.1
  dir2 := data.2.1

omit [Fintype F] [DecidableEq F] in
theorem affPlaneThroughPointParam_mem (x : Fin 3 → F) (data : PlaneThroughPointParam F) :
    (affPlaneThroughPointParam x data).mem x := by
  refine ⟨data.2.2, ?_⟩
  ext i
  simp [affPlaneThroughPointParam, AffPlane.pointAt]
  ring

omit [Fintype F] [DecidableEq F] in
theorem affPlaneThroughPointParam_surjective (x : Fin 3 → F) :
    Function.Surjective
      (fun data : PlaneThroughPointParam F =>
        (⟨affPlaneThroughPointParam x data,
          affPlaneThroughPointParam_mem x data⟩ : {p : AffPlane F 3 // p.mem x})) := by
  intro p
  rcases p with ⟨p, hp⟩
  rcases hp with ⟨st, hst⟩
  refine ⟨(p.dir1, p.dir2, st), ?_⟩
  apply Subtype.ext
  apply (AffPlane.equivProd F 3).injective
  simp [AffPlane.equivProd, affPlaneThroughPointParam]
  ext i
  have hx := congrFun hst i
  simp [AffPlane.pointAt] at hx
  rw [← hx]
  ring

omit [Field F] [DecidableEq F] in
theorem card_planeThroughPointParam :
    Fintype.card (PlaneThroughPointParam F) = Fintype.card F ^ 8 := by
  simp [PlaneThroughPointParam]
  ring

omit [Field F] [DecidableEq F] in
theorem card_affPlane_dim3 : Fintype.card (AffPlane F 3) = Fintype.card F ^ 9 := by
  rw [Fintype.card_congr (AffPlane.equivProd F 3)]
  simp
  ring

/-! ##### Fixed-direction incidence counts -/

/--
Auxiliary parameters for a pair of direction vectors whose span contains a
fixed nonzero vector `v`.

The left summand covers witnesses `v = a • u + b • w` with `b ≠ 0`; the right
summand covers the remaining case `b = 0`, hence `a ≠ 0`.
-/
abbrev DirectionPairSpanningVectorParam (F : Type*) [Zero F] :=
  ((Fin 3 → F) × F × {b : F // b ≠ 0}) ⊕ ({a : F // a ≠ 0} × (Fin 3 → F))

/-- A direction pair generated from `DirectionPairSpanningVectorParam`. -/
def directionPairSpanningVector (v : Fin 3 → F) :
    DirectionPairSpanningVectorParam F →
      {dirs : (Fin 3 → F) × (Fin 3 → F) //
        v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F))}
  | Sum.inl data =>
      let u := data.1
      let a := data.2.1
      let b := data.2.2.1
      ⟨(u, fun i => b⁻¹ * (v i - a * u i)), by
        rw [Submodule.mem_span_pair]
        refine ⟨a, b, ?_⟩
        ext i
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hb : b * b⁻¹ = 1 := mul_inv_cancel₀ data.2.2.2
        rw [← mul_assoc, hb]
        ring⟩
  | Sum.inr data =>
      let a := data.1.1
      let u := data.2
      ⟨(fun i => a⁻¹ * v i, u), by
        rw [Submodule.mem_span_pair]
        refine ⟨a, 0, ?_⟩
        ext i
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have ha : a * a⁻¹ = 1 := mul_inv_cancel₀ data.1.2
        rw [← mul_assoc, ha]
        ring⟩

omit [Fintype F] in
/--
Every direction pair spanning a fixed nonzero vector is generated by
`DirectionPairSpanningVectorParam`.
-/
theorem directionPairSpanningVector_surjective {v : Fin 3 → F} (hv : v ≠ 0) :
    Function.Surjective (directionPairSpanningVector (F := F) v) := by
  intro dirs
  rcases dirs with ⟨dirs, hspan⟩
  rcases dirs with ⟨u, w⟩
  rw [Submodule.mem_span_pair] at hspan
  obtain ⟨a, b, hab⟩ := hspan
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha0
      apply hv
      rw [← hab]
      ext i
      simp [ha0, hb, Pi.add_apply]
    refine ⟨Sum.inr (⟨⟨a, ha⟩, w⟩), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · ext i
      have hi := congrFun hab i
      simp [hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      calc
        a⁻¹ * v i = a⁻¹ * (a * u i) := by rw [← hi]
        _ = u i := by
          rw [← mul_assoc, inv_mul_cancel₀ ha]
          simp
    · rfl
  · refine ⟨Sum.inl (⟨u, a, ⟨b, hb⟩⟩), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext i
      have hi := congrFun hab i
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hbw : b * w i = v i - a * u i := by
        rw [← hi]
        ring
      calc
        b⁻¹ * (v i - a * u i) = b⁻¹ * (b * w i) := by rw [hbw]
        _ = w i := by
          rw [← mul_assoc, inv_mul_cancel₀ hb]
          simp

/--
There are at most `|F|^5` ordered direction pairs in `F^3` whose span contains a
fixed nonzero vector.
-/
theorem card_directionPairSpanningVectorParam_le :
    Fintype.card (DirectionPairSpanningVectorParam F) ≤ Fintype.card F ^ 5 := by
  classical
  simp [DirectionPairSpanningVectorParam]
  let q := Fintype.card F
  have hq : 1 ≤ q := Nat.succ_le_of_lt (Fintype.card_pos (α := F))
  have hcast :
      ((q ^ 3 * (q * (q - 1)) + (q - 1) * q ^ 3 : ℕ) : ℤ) ≤
        ((q ^ 5 : ℕ) : ℤ) := by
    have hpred : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    push_cast
    rw [hpred]
    ring_nf
    have hnonneg : (0 : ℤ) ≤ (q : ℤ) ^ 3 := by positivity
    nlinarith
  exact_mod_cast hcast

/--
For a fixed nonzero vector in `F³`, a random ordered pair of direction vectors
spans it with probability at most `1 / |F|`.
-/
theorem eventProb_directionPair_dir_mem_span_le_inv_card {v : Fin 3 → F} (hv : v ≠ 0) :
    eventProb (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
      v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F))) ≤
        1 / (Fintype.card F : ℝ) := by
  classical
  have hsurj := directionPairSpanningVector_surjective (F := F) hv
  have hcard_sub :
      Fintype.card
        {dirs : (Fin 3 → F) × (Fin 3 → F) //
          v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F))} ≤
        Fintype.card (DirectionPairSpanningVectorParam F) :=
    Fintype.card_le_of_surjective _ hsurj
  have hfilter :
      (Finset.univ.filter (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F)))).card ≤
          Fintype.card (DirectionPairSpanningVectorParam F) := by
    rw [← Fintype.card_subtype (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
      v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F)))]
    exact hcard_sub
  unfold eventProb Probability.avg
  have hFpos_nat : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hFpos_nat
  have hnum_le :
      ((Finset.univ.filter (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F)))).card : ℝ) ≤
          (Fintype.card (DirectionPairSpanningVectorParam F) : ℝ) := by
    exact_mod_cast hfilter
  have hparam_le : (Fintype.card (DirectionPairSpanningVectorParam F) : ℝ) ≤
      ((Fintype.card F ^ 5 : ℕ) : ℝ) := by
    exact_mod_cast card_directionPairSpanningVectorParam_le (F := F)
  have hsum :
      (∑ dirs : (Fin 3 → F) × (Fin 3 → F),
          if v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F))
          then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
          v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F)))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun dirs _ => by
      by_cases h : v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F)) <;>
        simp [h])
  have hcard_dirs :
      Fintype.card ((Fin 3 → F) × (Fin 3 → F)) = Fintype.card F ^ 6 := by
    simp
    ring
  rw [hsum, hcard_dirs]
  calc
    ((Finset.univ.filter (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F)))).card : ℝ) /
        ((Fintype.card F ^ 6 : ℕ) : ℝ)
        ≤ ((Fintype.card F ^ 5 : ℕ) : ℝ) /
            ((Fintype.card F ^ 6 : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right (hnum_le.trans hparam_le) (Nat.cast_nonneg _)
    _ = 1 / (Fintype.card F : ℝ) := by
        norm_num
        field_simp [ne_of_gt hFpos]

/-- Linear independence of an ordered pair of direction vectors in `F³`. -/
def DirectionPairIndep (dirs : (Fin 3 → F) × (Fin 3 → F)) : Prop :=
  ∀ a b : F, (∀ i, a * dirs.1 i + b * dirs.2 i = 0) → a = 0 ∧ b = 0

/-- Parameters covering ordered dependent direction pairs in `F³`. -/
abbrev DependentDirectionPairParam (F : Type*) [Zero F] :=
  (Fin 3 → F) ⊕ ((Fin 3 → F) × F)

/-- A dependent direction pair generated from `DependentDirectionPairParam`. -/
def dependentDirectionPair :
    DependentDirectionPairParam F →
      {dirs : (Fin 3 → F) × (Fin 3 → F) // ¬ DirectionPairIndep (F := F) dirs}
  | Sum.inl w =>
      ⟨(0, w), by
        intro hindep
        have hcomb : ∀ i, (1 : F) * (0 : Fin 3 → F) i + 0 * w i = 0 := by
          intro i
          simp
        have h := hindep 1 0 hcomb
        exact one_ne_zero h.1⟩
  | Sum.inr data =>
      ⟨(data.1, fun i => data.2 * data.1 i), by
        intro hindep
        have hcomb :
            ∀ i, (-data.2) * data.1 i + 1 * (fun i => data.2 * data.1 i) i = 0 := by
          intro i
          ring
        have h := hindep (-data.2) 1 hcomb
        exact one_ne_zero h.2⟩

omit [Fintype F] in
/-- Every dependent ordered direction pair is generated by `DependentDirectionPairParam`. -/
theorem dependentDirectionPair_surjective :
    Function.Surjective (dependentDirectionPair (F := F)) := by
  classical
  intro dirs
  rcases dirs with ⟨dirs, hdep⟩
  rcases dirs with ⟨u, w⟩
  rw [DirectionPairIndep] at hdep
  push Not at hdep
  obtain ⟨a, b, hcomb, hnontriv⟩ := hdep
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha
      exact hnontriv ha hb
    have hu : u = 0 := by
      ext i
      have hi := hcomb i
      simp [hb, ha] at hi
      exact hi
    refine ⟨Sum.inl w, ?_⟩
    apply Subtype.ext
    simp [dependentDirectionPair, hu]
  · refine ⟨Sum.inr (u, -(b⁻¹ * a)), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext i
      have hi := hcomb i
      have hbwi : b * w i = -(a * u i) := by
        linear_combination hi
      calc
        (-(b⁻¹ * a)) * u i = b⁻¹ * (-(a * u i)) := by ring
        _ = b⁻¹ * (b * w i) := by rw [hbwi]
        _ = w i := by
          rw [← mul_assoc, inv_mul_cancel₀ hb]
          simp

omit [DecidableEq F] in
/-- There are at most `|F|^5` ordered dependent direction pairs in `F³`. -/
theorem card_dependentDirectionPairParam_le :
    Fintype.card (DependentDirectionPairParam F) ≤ Fintype.card F ^ 5 := by
  classical
  simp [DependentDirectionPairParam]
  let q := Fintype.card F
  have hq : 2 ≤ q := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hcast : ((q ^ 3 + q ^ 3 * q : ℕ) : ℤ) ≤ ((q ^ 5 : ℕ) : ℤ) := by
    push_cast
    have hqz : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := by linarith
    have hquad : (0 : ℤ) ≤ (q : ℤ) ^ 2 - (q : ℤ) - 1 := by
      have hrewrite :
          (q : ℤ) ^ 2 - (q : ℤ) - 1 =
            (q : ℤ) * ((q : ℤ) - 2) + ((q : ℤ) - 1) := by
        ring
      rw [hrewrite]
      have hq_minus_two : (0 : ℤ) ≤ (q : ℤ) - 2 := by linarith
      have hq_minus_one : (0 : ℤ) ≤ (q : ℤ) - 1 := by linarith
      exact add_nonneg (mul_nonneg hq_nonneg hq_minus_two) hq_minus_one
    have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := by positivity
    have hprod : (0 : ℤ) ≤ (q : ℤ) ^ 3 * ((q : ℤ) ^ 2 - (q : ℤ) - 1) :=
      mul_nonneg hq3 hquad
    nlinarith
  exact_mod_cast hcast

/--
A random ordered pair of direction vectors in `F³` is dependent with probability
`≤ 1 / |F|`.
-/
theorem eventProb_directionPair_not_indep_le_inv_card :
    eventProb (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
      ¬ DirectionPairIndep (F := F) dirs) ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  let : DecidablePred (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
      ¬ DirectionPairIndep (F := F) dirs) := Classical.decPred _
  have hsurj := dependentDirectionPair_surjective (F := F)
  have hcard_sub :
      Fintype.card
        {dirs : (Fin 3 → F) × (Fin 3 → F) //
          ¬ DirectionPairIndep (F := F) dirs} ≤
        Fintype.card (DependentDirectionPairParam F) :=
    Fintype.card_le_of_surjective _ hsurj
  have hfilter :
      (Finset.univ.filter (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        ¬ DirectionPairIndep (F := F) dirs)).card ≤
          Fintype.card (DependentDirectionPairParam F) := by
    rw [← Fintype.card_subtype (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
      ¬ DirectionPairIndep (F := F) dirs)]
    exact hcard_sub
  unfold eventProb
  rw [@Probability.avg_dite_indicator ((Fin 3 → F) × (Fin 3 → F)) _ _
    (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
      ¬ DirectionPairIndep (F := F) dirs) inferInstance]
  have hFpos_nat : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hFpos_nat
  have hnum_le :
      ((Finset.univ.filter (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        ¬ DirectionPairIndep (F := F) dirs)).card : ℝ) ≤
          (Fintype.card (DependentDirectionPairParam F) : ℝ) := by
    exact_mod_cast hfilter
  have hparam_le : (Fintype.card (DependentDirectionPairParam F) : ℝ) ≤
      ((Fintype.card F ^ 5 : ℕ) : ℝ) := by
    exact_mod_cast card_dependentDirectionPairParam_le (F := F)
  have hcard_dirs :
      Fintype.card ((Fin 3 → F) × (Fin 3 → F)) = Fintype.card F ^ 6 := by
    simp
    ring
  rw [hcard_dirs]
  have hfirst :
      ((Finset.univ.filter (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        ¬ DirectionPairIndep (F := F) dirs)).card : ℝ) /
          ((Fintype.card F ^ 6 : ℕ) : ℝ) ≤
        ((Fintype.card F ^ 5 : ℕ) : ℝ) /
          ((Fintype.card F ^ 6 : ℕ) : ℝ) := by
    exact div_le_div_of_nonneg_right (hnum_le.trans hparam_le) (Nat.cast_nonneg _)
  have hsecond :
      ((Fintype.card F ^ 5 : ℕ) : ℝ) /
          ((Fintype.card F ^ 6 : ℕ) : ℝ) ≤
        1 / (Fintype.card F : ℝ) := by
    norm_num
    field_simp [ne_of_gt hFpos]
    norm_num
  convert hfirst.trans hsecond using 1

/-- Parameters covering affine-plane charts in `F³` with dependent directions. -/
abbrev NonindepAffPlaneParam (F : Type*) [Zero F] :=
  (Fin 3 → F) × DependentDirectionPairParam F

/-- The affine plane generated from a base point and a dependent direction-pair parameter. -/
def nonindepAffPlaneParam :
    NonindepAffPlaneParam F → {p : AffPlane F 3 // ¬ p.Indep}
  | data =>
      let dirs := dependentDirectionPair (F := F) data.2
      ⟨{ base := data.1, dir1 := dirs.1.1, dir2 := dirs.1.2 }, by
        simpa [AffPlane.Indep, DirectionPairIndep] using dirs.2⟩

omit [Fintype F] in
/-- Every affine-plane chart with dependent directions is generated by
`NonindepAffPlaneParam`. -/
theorem nonindepAffPlaneParam_surjective :
    Function.Surjective (nonindepAffPlaneParam (F := F)) := by
  intro p
  rcases p with ⟨p, hp⟩
  have hdep : ¬ DirectionPairIndep (F := F) (p.dir1, p.dir2) := by
    simpa [AffPlane.Indep, DirectionPairIndep] using hp
  obtain ⟨data, hdata⟩ :=
    dependentDirectionPair_surjective (F := F) ⟨(p.dir1, p.dir2), hdep⟩
  refine ⟨(p.base, data), ?_⟩
  apply Subtype.ext
  apply (AffPlane.equivProd F 3).injective
  simp [AffPlane.equivProd, nonindepAffPlaneParam]
  exact congrArg Subtype.val hdata

omit [DecidableEq F] in
/-- The parameter space for affine planes with dependent directions has size at
most `|F|^8`. -/
theorem card_nonindepAffPlaneParam_le :
    Fintype.card (NonindepAffPlaneParam F) ≤ Fintype.card F ^ 8 := by
  classical
  rw [show Fintype.card (NonindepAffPlaneParam F) =
      Fintype.card (Fin 3 → F) * Fintype.card (DependentDirectionPairParam F) by
    simp [NonindepAffPlaneParam]]
  calc
    Fintype.card (Fin 3 → F) * Fintype.card (DependentDirectionPairParam F)
        ≤ Fintype.card F ^ 3 * Fintype.card F ^ 5 := by
          gcongr
          · simp
          · exact card_dependentDirectionPairParam_le (F := F)
    _ = Fintype.card F ^ 8 := by ring

omit [DecidableEq F] in
/--
A random raw affine-plane chart in `F³` is degenerate with probability at most
`1 / |F|`.
-/
theorem eventProb_affPlane_not_indep_le_inv_card :
    eventProb (fun p : AffPlane F 3 => ¬ p.Indep) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  let : DecidablePred (fun p : AffPlane F 3 => ¬ p.Indep) := Classical.decPred _
  have hsurj := nonindepAffPlaneParam_surjective (F := F)
  have hcard_sub : Fintype.card {p : AffPlane F 3 // ¬ p.Indep} ≤
      Fintype.card (NonindepAffPlaneParam F) :=
    Fintype.card_le_of_surjective _ hsurj
  have hfilter : (Finset.univ.filter (fun p : AffPlane F 3 => ¬ p.Indep)).card ≤
      Fintype.card (NonindepAffPlaneParam F) := by
    rw [← Fintype.card_subtype (fun p : AffPlane F 3 => ¬ p.Indep)]
    exact hcard_sub
  unfold eventProb
  rw [@Probability.avg_dite_indicator (AffPlane F 3) _ _
    (fun p : AffPlane F 3 => ¬ p.Indep) inferInstance]
  have hFpos_nat : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hFpos_nat
  have hnum_le : ((Finset.univ.filter (fun p : AffPlane F 3 => ¬ p.Indep)).card : ℝ) ≤
      (Fintype.card (NonindepAffPlaneParam F) : ℝ) := by
    exact_mod_cast hfilter
  have hparam_le : (Fintype.card (NonindepAffPlaneParam F) : ℝ) ≤
      ((Fintype.card F ^ 8 : ℕ) : ℝ) := by
    exact_mod_cast card_nonindepAffPlaneParam_le (F := F)
  rw [card_affPlane_dim3 (F := F)]
  have hfirst :
      ((Finset.univ.filter (fun p : AffPlane F 3 => ¬ p.Indep)).card : ℝ) /
          ((Fintype.card F ^ 9 : ℕ) : ℝ) ≤
        ((Fintype.card F ^ 8 : ℕ) : ℝ) /
          ((Fintype.card F ^ 9 : ℕ) : ℝ) := by
    exact div_le_div_of_nonneg_right (hnum_le.trans hparam_le) (Nat.cast_nonneg _)
  have hsecond :
      ((Fintype.card F ^ 8 : ℕ) : ℝ) /
          ((Fintype.card F ^ 9 : ℕ) : ℝ) ≤
        1 / (Fintype.card F : ℝ) := by
    norm_num
    field_simp [ne_of_gt hFpos]
    norm_num
  convert hfirst.trans hsecond using 1

/-- Parameters for affine planes whose direction span contains a fixed vector. -/
abbrev PlaneWithDirSpanVectorParam (F : Type*) [Zero F] :=
  (Fin 3 → F) × DirectionPairSpanningVectorParam F

/-- The affine plane generated by `PlaneWithDirSpanVectorParam`. -/
def affPlaneWithDirSpanVectorParam (v : Fin 3 → F)
    (data : PlaneWithDirSpanVectorParam F) : AffPlane F 3 where
  base := data.1
  dir1 := (directionPairSpanningVector (F := F) v data.2).1.1
  dir2 := (directionPairSpanningVector (F := F) v data.2).1.2

omit [Fintype F] [DecidableEq F] in
/-- The generated affine plane has `v` in its direction span. -/
theorem affPlaneWithDirSpanVectorParam_mem_dirSpan (v : Fin 3 → F)
    (data : PlaneWithDirSpanVectorParam F) :
    v ∈ (affPlaneWithDirSpanVectorParam (F := F) v data).dirSpan := by
  exact (directionPairSpanningVector (F := F) v data.2).property

omit [Fintype F] in
/--
Every affine-plane chart whose direction span contains a fixed nonzero vector is
generated by `PlaneWithDirSpanVectorParam`.
-/
theorem affPlaneWithDirSpanVectorParam_surjective {v : Fin 3 → F} (hv : v ≠ 0) :
    Function.Surjective
      (fun data : PlaneWithDirSpanVectorParam F =>
        (⟨affPlaneWithDirSpanVectorParam (F := F) v data,
          affPlaneWithDirSpanVectorParam_mem_dirSpan (F := F) v data⟩ :
            {w : AffPlane F 3 // v ∈ w.dirSpan})) := by
  intro w
  rcases w with ⟨w, hw⟩
  obtain ⟨dirs, hdirs⟩ := directionPairSpanningVector_surjective (F := F) hv
    ⟨(w.dir1, w.dir2), hw⟩
  refine ⟨(w.base, dirs), ?_⟩
  apply Subtype.ext
  apply (AffPlane.equivProd F 3).injective
  simp [AffPlane.equivProd, affPlaneWithDirSpanVectorParam]
  exact congrArg Subtype.val hdirs

/-- The parameter space for affine planes containing a fixed direction has size
at most `|F|^8`. -/
theorem card_planeWithDirSpanVectorParam_le :
    Fintype.card (PlaneWithDirSpanVectorParam F) ≤ Fintype.card F ^ 8 := by
  classical
  rw [show Fintype.card (PlaneWithDirSpanVectorParam F) =
      Fintype.card (Fin 3 → F) * Fintype.card (DirectionPairSpanningVectorParam F) by
    simp [PlaneWithDirSpanVectorParam]]
  calc
    Fintype.card (Fin 3 → F) * Fintype.card (DirectionPairSpanningVectorParam F)
        ≤ Fintype.card F ^ 3 * Fintype.card F ^ 5 := by
          gcongr
          · simp
          · exact card_directionPairSpanningVectorParam_le (F := F)
    _ = Fintype.card F ^ 8 := by ring

/--
A random parameterized affine plane in `F^3` has direction span containing a
fixed nonzero vector with probability at most `1 / |F|`.
-/
theorem eventProb_affPlane_dir_mem_dirSpan_le_inv_card {v : Fin 3 → F} (hv : v ≠ 0) :
    eventProb (fun w : AffPlane F 3 => v ∈ w.dirSpan) ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hsurj := affPlaneWithDirSpanVectorParam_surjective (F := F) hv
  have hcard_sub : Fintype.card {w : AffPlane F 3 // v ∈ w.dirSpan} ≤
      Fintype.card (PlaneWithDirSpanVectorParam F) :=
    Fintype.card_le_of_surjective _ hsurj
  have hfilter : (Finset.univ.filter (fun w : AffPlane F 3 => v ∈ w.dirSpan)).card ≤
      Fintype.card (PlaneWithDirSpanVectorParam F) := by
    rw [← Fintype.card_subtype (fun w : AffPlane F 3 => v ∈ w.dirSpan)]
    exact hcard_sub
  unfold eventProb Probability.avg
  have hFpos_nat : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hFpos_nat
  have hnum_le : ((Finset.univ.filter (fun w : AffPlane F 3 => v ∈ w.dirSpan)).card : ℝ) ≤
      (Fintype.card (PlaneWithDirSpanVectorParam F) : ℝ) := by
    exact_mod_cast hfilter
  have hparam_le : (Fintype.card (PlaneWithDirSpanVectorParam F) : ℝ) ≤
      ((Fintype.card F ^ 8 : ℕ) : ℝ) := by
    exact_mod_cast card_planeWithDirSpanVectorParam_le (F := F)
  have hsum :
      (∑ w : AffPlane F 3, if v ∈ w.dirSpan then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun w : AffPlane F 3 => v ∈ w.dirSpan)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun w _ => by by_cases h : v ∈ w.dirSpan <;> simp [h])
  rw [hsum, card_affPlane_dim3 (F := F)]
  calc
    ((Finset.univ.filter (fun w : AffPlane F 3 => v ∈ w.dirSpan)).card : ℝ) /
        ((Fintype.card F ^ 9 : ℕ) : ℝ)
        ≤ ((Fintype.card F ^ 8 : ℕ) : ℝ) /
            ((Fintype.card F ^ 9 : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right (hnum_le.trans hparam_le) (Nat.cast_nonneg _)
    _ = 1 / (Fintype.card F : ℝ) := by
        norm_num
        field_simp [ne_of_gt hFpos]

omit [Fintype F] [DecidableEq F] in
/-- A nondegenerate affine line has nonzero direction vector. -/
theorem AffLine.dir_ne_zero_of_nondegenerate {d : ℕ} {ℓ : AffLine F d}
    (hℓ : ℓ.Nondegenerate) :
    ℓ.dir ≠ 0 := by
  rcases hℓ with ⟨i, hi⟩
  intro hzero
  exact hi (congrFun hzero i)

omit [Fintype F] [DecidableEq F] in
/--
In `F^3`, an independent affine plane meets every nondegenerate affine line
whose direction is not parallel to the plane.
-/
theorem exists_line_point_mem_of_indep_of_line_dir_not_mem_dirSpan
    {w : AffPlane F 3} {ℓ : AffLine F 3}
    (hw : w.Indep) (hℓ : ℓ.Nondegenerate) (hdir : ℓ.dir ∉ w.dirSpan) :
    ∃ t : F, w.mem (ℓ.pointAt t) := by
  set L : Submodule F (Fin 3 → F) := Submodule.span F ({ℓ.dir} : Set (Fin 3 → F))
    with hLdef
  have hwfin : Module.finrank F w.dirSpan = 2 := w.dirSpan_finrank_eq_of_indep hw
  have hLfin : Module.finrank F L = 1 := by
    have hdir_ne : ℓ.dir ≠ 0 := AffLine.dir_ne_zero_of_nondegenerate hℓ
    rw [hLdef, finrank_span_singleton]
    simp [hdir_ne]
  have hinf_bot : w.dirSpan ⊓ L = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    rcases hx with ⟨hxw, hxL⟩
    change x ∈ Submodule.span F ({ℓ.dir} : Set (Fin 3 → F)) at hxL
    rw [Submodule.mem_span_singleton] at hxL
    rcases hxL with ⟨c, hc⟩
    by_cases hc0 : c = 0
    · rw [hc0] at hc
      simp at hc
      simpa using hc.symm
    · exfalso
      apply hdir
      have hxw' : (c⁻¹) • (x : Fin 3 → F) ∈ w.dirSpan := w.dirSpan.smul_mem (c⁻¹) hxw
      rw [← hc] at hxw'
      simpa [smul_smul, inv_mul_cancel₀ hc0] using hxw'
  have hsup_fin : Module.finrank F ↥(w.dirSpan ⊔ L : Submodule F (Fin 3 → F)) = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (s := w.dirSpan) (t := L)
    rw [hinf_bot, hwfin, hLfin] at h
    simp at h
    omega
  have htop : w.dirSpan ⊔ L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hsup_fin]
    simp
  have hdiff : ℓ.base - w.base ∈ w.dirSpan ⊔ L := by
    rw [htop]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at hdiff
  rcases hdiff with ⟨y, hyw, z, hzL, hyz⟩
  change z ∈ Submodule.span F ({ℓ.dir} : Set (Fin 3 → F)) at hzL
  rw [Submodule.mem_span_singleton] at hzL
  rcases hzL with ⟨c, hcz⟩
  rw [AffPlane.dirSpan, Submodule.mem_span_pair] at hyw
  rcases hyw with ⟨a, b, hy⟩
  refine ⟨-c, ?_⟩
  refine ⟨![a, b], ?_⟩
  ext i
  have hyi := congrFun hy i
  have hzi := congrFun hcz i
  have hyzi := congrFun hyz i
  simp [AffPlane.pointAt, AffLine.pointAt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hyi hzi hyzi ⊢
  calc
    w.base i + a * w.dir1 i + b * w.dir2 i =
        w.base i + (a * w.dir1 i + b * w.dir2 i) := by ring
    _ = w.base i + y i := by rw [hyi]
    _ = ℓ.base i - z i := by
      have hy_expr : y i = ℓ.base i - w.base i - z i := by
        calc
          y i = (y i + z i) - z i := by ring
          _ = (ℓ.base i - w.base i) - z i := by rw [hyzi]
          _ = ℓ.base i - w.base i - z i := by ring
      rw [hy_expr]
      ring
    _ = ℓ.base i + -(c * ℓ.dir i) := by
      rw [hzi]
      ring

omit [Fintype F] [DecidableEq F] in
/--
Contrapositive line-miss form: an independent plane in `F^3` that misses a
nondegenerate line has the line direction in its direction span.
-/
theorem line_dir_mem_dirSpan_of_indep_of_misses_line {w : AffPlane F 3} {ℓ : AffLine F 3}
    (hw : w.Indep) (hℓ : ℓ.Nondegenerate) (hmiss : ¬ ∃ t : F, w.mem (ℓ.pointAt t)) :
    ℓ.dir ∈ w.dirSpan := by
  by_contra hdir
  exact hmiss (exists_line_point_mem_of_indep_of_line_dir_not_mem_dirSpan hw hℓ hdir)

/--
Line-direction form of the fixed-direction count used in Claim 3.
-/
theorem eventProb_affPlane_line_dir_mem_dirSpan_le_inv_card (ℓ : AffLine F 3)
    (hℓ : ℓ.Nondegenerate) :
    eventProb (fun w : AffPlane F 3 => ℓ.dir ∈ w.dirSpan) ≤
      1 / (Fintype.card F : ℝ) :=
  eventProb_affPlane_dir_mem_dirSpan_le_inv_card (F := F)
    (AffLine.dir_ne_zero_of_nondegenerate hℓ)

/--
Claim 3's line-miss probability for independent affine-plane charts: a random
independent `F^3` plane misses a fixed nondegenerate line only when its
direction span contains the line direction, an event of probability `≤ 1/|F|`.
-/
theorem eventProb_affPlane_indep_misses_line_le_inv_card (ℓ : AffLine F 3)
    (hℓ : ℓ.Nondegenerate) :
    eventProb (fun w : AffPlane F 3 => w.Indep ∧ ¬ ∃ t : F, w.mem (ℓ.pointAt t)) ≤
      1 / (Fintype.card F : ℝ) := by
  refine (Probability.eventProb_mono ?_).trans
    (eventProb_affPlane_line_dir_mem_dirSpan_le_inv_card (F := F) ℓ hℓ)
  intro w hw
  exact line_dir_mem_dirSpan_of_indep_of_misses_line hw.1 hℓ hw.2

/--
Endpoint-chart form of the same line-miss estimate used in Claim 3.
-/
theorem eventProb_affPlane_indep_missesIntersectionChart_le_inv_card
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ) :
    eventProb (fun w : AffPlane F 3 =>
      w.Indep ∧ ¬ planeMeetsIntersectionChart p ℓp w) ≤
      1 / (Fintype.card F : ℝ) := by
  refine (Probability.eventProb_mono ?_).trans
    (eventProb_affPlane_indep_misses_line_le_inv_card (F := F) ℓ hline.1)
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro hmeet
  exact hw.2 ((planeMeetsIntersectionChart_iff_exists_line_point_mem hcharts hline).mpr hmeet)

omit [DecidableEq F] in
/--
A random parameterized affine plane in `F³` contains a fixed point with
probability at most `1 / |F|`.
-/
theorem eventProb_affPlane_mem_le_inv_card (x : Fin 3 → F) :
    eventProb (fun p : AffPlane F 3 => p.mem x) ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hsurj := affPlaneThroughPointParam_surjective (F := F) x
  have hcard_sub : Fintype.card {p : AffPlane F 3 // p.mem x} ≤
      Fintype.card (PlaneThroughPointParam F) :=
    Fintype.card_le_of_surjective _ hsurj
  have hfilter : (Finset.univ.filter (fun p : AffPlane F 3 => p.mem x)).card ≤
      Fintype.card (PlaneThroughPointParam F) := by
    rw [← Fintype.card_subtype (fun p : AffPlane F 3 => p.mem x)]
    exact hcard_sub
  unfold eventProb Probability.avg
  have hFpos_nat : 0 < Fintype.card F := Fintype.card_pos_iff.mpr inferInstance
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hFpos_nat
  have hnum_le : ((Finset.univ.filter (fun p : AffPlane F 3 => p.mem x)).card : ℝ) ≤
      (Fintype.card (PlaneThroughPointParam F) : ℝ) := by
    exact_mod_cast hfilter
  have hsum :
      (∑ p : AffPlane F 3, if p.mem x then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun p : AffPlane F 3 => p.mem x)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun p _ => by by_cases h : p.mem x <;> simp [h])
  rw [card_planeThroughPointParam (F := F)] at hnum_le
  rw [hsum, card_affPlane_dim3 (F := F)]
  calc
    ((Finset.univ.filter (fun p : AffPlane F 3 => p.mem x)).card : ℝ) /
        ((Fintype.card F ^ 9 : ℕ) : ℝ)
        ≤ ((Fintype.card F ^ 8 : ℕ) : ℝ) /
            ((Fintype.card F ^ 9 : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
    _ = 1 / (Fintype.card F : ℝ) := by
        norm_num
        field_simp [ne_of_gt hFpos]

/--
Union bound for a finite family of target points: a random parameterized plane
in `F³` contains one of them with probability at most `|S| / |F|`.
-/
theorem eventProb_affPlane_mem_finset_le_card_div
    (S : Finset F) (x : F → Fin 3 → F) :
    eventProb (fun w : AffPlane F 3 => ∃ t ∈ S, w.mem (x t)) ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have heq : (fun w : AffPlane F 3 => ∃ t ∈ S, w.mem (x t)) =
      (fun w : AffPlane F 3 => ∃ t : {t : F // t ∈ S}, w.mem (x t.1)) := by
    funext w
    apply propext
    constructor
    · rintro ⟨t, htS, hmem⟩
      exact ⟨⟨t, htS⟩, hmem⟩
    · rintro ⟨t, hmem⟩
      exact ⟨t.1, t.2, hmem⟩
  rw [heq]
  calc
    eventProb (fun w : AffPlane F 3 => ∃ t : {t : F // t ∈ S}, w.mem (x t.1))
        ≤ ∑ t : {t : F // t ∈ S},
            eventProb (fun w : AffPlane F 3 => w.mem (x t.1)) :=
          Probability.eventProb_exists_le_sum (Ω := AffPlane F 3) (ι := {t : F // t ∈ S})
            (fun t (w : AffPlane F 3) => w.mem (x t.1))
    _ ≤ ∑ _t : {t : F // t ∈ S}, (1 / (Fintype.card F : ℝ)) := by
      gcongr
      exact eventProb_affPlane_mem_le_inv_card _
    _ = (S.card : ℝ) / (Fintype.card F : ℝ) := by
      have hcard_sub : Fintype.card {t : F // t ∈ S} = S.card := by
        rw [Fintype.card_subtype]
        simp
      rw [Finset.sum_const, Finset.card_univ, hcard_sub]
      ring

theorem eventProb_planeMeetsTwoLineAgreeSet_le_card_div
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F)
    (p q : AffPlane F 3) (ℓp ℓq : AffLine F 2) :
    eventProb (fun w : AffPlane F 3 => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w) ≤
      ((twoLineAgreeSet (T p) (T q) ℓp ℓq).card : ℝ) / (Fintype.card F : ℝ) := by
  simpa [planeMeetsTwoLineAgreeSet] using
    eventProb_affPlane_mem_finset_le_card_div
      (F := F) (S := twoLineAgreeSet (T p) (T q) ℓp ℓq)
      (x := fun t => p.pointAt (ℓp.pointAt t))

theorem PlaneTableDegreeLE.eventProb_planeMeetsTwoLineAgreeSet_le_of_not_planePairGraphEdge
    {r : ℕ} {T : AffPlane F 3 → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    eventProb (fun w : AffPlane F 3 => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  have hmeet := eventProb_planeMeetsTwoLineAgreeSet_le_card_div T p q ℓp ℓq
  have hcard := hT.twoLineAgreeSet_card_le_of_not_planePairGraphEdge hline hcharts hnot
  refine hmeet.trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/--
The residual geometry event in the graph-edge form of Claim 3: the third plane
has one distinct endpoint-third-plane pair outside the sampled
line-intersection space, or it misses the endpoint intersection chart.

Endpoint-equality cases are excluded here because, for a non-edge `(p, q)`, a
third vertex equal to `p` or `q` is not a common neighbour and never needs to be
covered by the residual event.
-/
def planePairGraphBadGeometry {d : ℕ}
    (p q : AffPlane F d) (ℓp : AffLine F 2) (w : AffPlane F d) : Prop :=
  (p ≠ w ∧ ¬ p.intersectByLine w) ∨ (w ≠ q ∧ ¬ w.intersectByLine q) ∨
    ¬ planeMeetsIntersectionChart p ℓp w

/--
Event-level Claim 3 contradiction: a third plane meeting `ℓ'` cannot be a
common neighbour of the two endpoint planes.
-/
theorem not_both_planePairAccepts_of_planeMeetsTwoLineDisagreeSet {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hmeet : planeMeetsTwoLineDisagreeSet T p q ℓp ℓq w) :
    ¬ (planePairAccepts T (p, w) ∧ planePairAccepts T (w, q)) := by
  rcases hmeet with ⟨t, ht, sw, hsw⟩
  exact not_both_planePairAccepts_of_mem_twoLineDisagreeSet hcharts ht hsw

/--
Contrapositive event form: every common neighbour avoids the endpoint
disagreement set `ℓ'`.
-/
theorem not_planeMeetsTwoLineDisagreeSet_of_common_neighbor {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hpw : planePairAccepts T (p, w)) (hwq : planePairAccepts T (w, q)) :
    ¬ planeMeetsTwoLineDisagreeSet T p q ℓp ℓq w := by
  intro hmeet
  exact not_both_planePairAccepts_of_planeMeetsTwoLineDisagreeSet hcharts hmeet ⟨hpw, hwq⟩

/--
Sampled graph-neighbour form of Claim 3's local exclusion.  Once the two
third-plane pairs are known to be genuine sampled pairs, graph adjacency
reduces to test acceptance, so a common graph neighbour cannot hit the endpoint
disagreement set.
-/
theorem not_planeMeetsTwoLineDisagreeSet_of_sampled_graph_common_neighbor {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hpw_ne : p ≠ w) (hpw_inter : p.intersectByLine w)
    (hwq_ne : w ≠ q) (hwq_inter : w.intersectByLine q)
    (hpw : planePairGraphEdge T p w) (hwq : planePairGraphEdge T w q) :
    ¬ planeMeetsTwoLineDisagreeSet T p q ℓp ℓq w :=
  not_planeMeetsTwoLineDisagreeSet_of_common_neighbor hcharts
    (planePairAccepts_of_planePairGraphEdge_of_ne_of_intersectByLine hpw hpw_ne hpw_inter)
    (planePairAccepts_of_planePairGraphEdge_of_ne_of_intersectByLine hwq hwq_ne hwq_inter)

/--
Probability form of the preceding inclusion: the common-neighbour probability is
bounded by the probability that the random third plane avoids `ℓ'`.
-/
theorem commonNeighborProb_planePairAccepts_le_not_meetsTwoLineDisagreeSet {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) :
    commonNeighborProb (fun u v : AffPlane F d => planePairAccepts T (u, v)) p q ≤
      eventProb (fun w : AffPlane F d =>
        ¬ planeMeetsTwoLineDisagreeSet T p q ℓp ℓq w) := by
  rw [commonNeighborProb_eq_eventProb]
  exact Probability.eventProb_mono (fun w hw =>
    not_planeMeetsTwoLineDisagreeSet_of_common_neighbor hcharts hw.1 hw.2)

/-- Meeting the endpoint intersection chart means meeting either the agreement
set or the disagreement set of the endpoint restrictions. -/
theorem planeMeetsTwoLineAgreeSet_or_disagreeSet_of_meetsIntersectionChart {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hmeet : planeMeetsIntersectionChart p ℓp w) :
    planeMeetsTwoLineAgreeSet T p q ℓp ℓq w ∨
      planeMeetsTwoLineDisagreeSet T p q ℓp ℓq w := by
  rcases hmeet with ⟨t, sw, hsw⟩
  by_cases ht : t ∈ twoLineAgreeSet (T p) (T q) ℓp ℓq
  · exact Or.inl ⟨t, ht, sw, hsw⟩
  · have htdis : t ∈ twoLineDisagreeSet (T p) (T q) ℓp ℓq := by
      simp only [twoLineAgreeSet, twoLineDisagreeSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢
      exact ht
    exact Or.inr ⟨t, htdis, sw, hsw⟩

/--
If a plane meets the endpoint intersection chart and avoids `ℓ'`, then it meets
the complementary agreement set.
-/
theorem planeMeetsTwoLineAgreeSet_of_meetsIntersectionChart_of_not_disagree {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hmeet : planeMeetsIntersectionChart p ℓp w)
    (hnot : ¬ planeMeetsTwoLineDisagreeSet T p q ℓp ℓq w) :
    planeMeetsTwoLineAgreeSet T p q ℓp ℓq w := by
  rcases planeMeetsTwoLineAgreeSet_or_disagreeSet_of_meetsIntersectionChart T hmeet with
    hagree | hdisagree
  · exact hagree
  · exact False.elim (hnot hdisagree)

/--
Graph-edge Claim 3 decomposition: every common graph neighbour either meets the
small endpoint agreement set or falls into the explicit residual bad-geometry
event.  The incidence count of Claim 3 then bounds the two events on the right.
-/
theorem commonNeighborProb_planePairGraphEdge_le_meetsAgree_add_badGeometry {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    commonNeighborProb (planePairGraphEdge T) p q ≤
      eventProb (fun w : AffPlane F d => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w) +
        eventProb (fun w : AffPlane F d => planePairGraphBadGeometry p q ℓp w) := by
  rw [commonNeighborProb_eq_eventProb]
  have hcover :
      ∀ w : AffPlane F d,
        planePairGraphEdge T p w ∧ planePairGraphEdge T w q →
          planeMeetsTwoLineAgreeSet T p q ℓp ℓq w ∨
            planePairGraphBadGeometry p q ℓp w ∨ False := by
    intro w hw
    by_cases hbad : planePairGraphBadGeometry p q ℓp w
    · exact Or.inr (Or.inl hbad)
    · have hpw_ne : p ≠ w := by
        intro hpw
        exact hnot (by simpa [hpw] using hw.2)
      have hwq_ne : w ≠ q := by
        intro hwq
        exact hnot (by simpa [hwq] using hw.1)
      have hpw_inter : p.intersectByLine w := by
        by_contra hpw
        exact hbad (Or.inl ⟨hpw_ne, hpw⟩)
      have hwq_inter : w.intersectByLine q := by
        by_contra hwq
        exact hbad (Or.inr (Or.inl ⟨hwq_ne, hwq⟩))
      have hmeet : planeMeetsIntersectionChart p ℓp w := by
        by_contra hmiss
        exact hbad (Or.inr (Or.inr hmiss))
      exact Or.inl
        (planeMeetsTwoLineAgreeSet_of_meetsIntersectionChart_of_not_disagree
          hmeet
          (not_planeMeetsTwoLineDisagreeSet_of_sampled_graph_common_neighbor hcharts
            hpw_ne hpw_inter hwq_ne hwq_inter hw.1 hw.2))
  have h := Probability.eventProb_union3_le
    (Bad := fun w : AffPlane F d =>
      planePairGraphEdge T p w ∧ planePairGraphEdge T w q)
    (A := fun w : AffPlane F d => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w)
    (B := fun w : AffPlane F d => planePairGraphBadGeometry p q ℓp w)
    (C := fun _w : AffPlane F d => False) hcover
  simpa using h

theorem PlaneTableDegreeLE.commonNeighborProb_planePairGraphEdge_le_alpha_add_badGeometry
    {r : ℕ} {T : AffPlane F 3 → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    commonNeighborProb (planePairGraphEdge T) p q ≤
      (r : ℝ) / (Fintype.card F : ℝ) +
        eventProb (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) := by
  calc
    commonNeighborProb (planePairGraphEdge T) p q
        ≤ eventProb (fun w : AffPlane F 3 => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w) +
            eventProb (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) :=
          commonNeighborProb_planePairGraphEdge_le_meetsAgree_add_badGeometry T hcharts hnot
    _ ≤ (r : ℝ) / (Fintype.card F : ℝ) +
        eventProb (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) := by
          have hsmall :=
            hT.eventProb_planeMeetsTwoLineAgreeSet_le_of_not_planePairGraphEdge
              hline hcharts hnot
          nlinarith

omit [Fintype F] [DecidableEq F] in
/--
If two points lie on an affine plane, their difference lies in the plane's
direction span.
-/
theorem AffPlane.sub_mem_dirSpan_of_mem {d : ℕ} {x y : Fin d → F}
    (p : AffPlane F d) (hx : p.mem x) (hy : p.mem y) :
    y - x ∈ p.dirSpan := by
  obtain ⟨sx, hsx⟩ := hx
  obtain ⟨sy, hsy⟩ := hy
  rw [AffPlane.dirSpan, Submodule.mem_span_pair]
  refine ⟨sy 0 - sx 0, sy 1 - sx 1, ?_⟩
  funext i
  have hsxi := congrFun hsx i
  have hsyi := congrFun hsy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [← hsxi, ← hsyi]
  simp [AffPlane.pointAt]
  ring

omit [Fintype F] [DecidableEq F] in
/--
If `x` lies on `p` and `y - x` is a direction of `p`, then `y` also lies on
`p`.  This is the affine-closure direction used when comparing charts with the
same direction span.
-/
theorem AffPlane.mem_of_sub_mem_dirSpan_of_mem {d : ℕ} {x y : Fin d → F}
    (p : AffPlane F d) (hx : p.mem x) (hsub : y - x ∈ p.dirSpan) :
    p.mem y := by
  obtain ⟨sx, hsx⟩ := hx
  have hmem : p.mem (x + (1 : F) • (y - x)) :=
    p.mem_add_smul_of_mem_dirSpan hsx hsub 1
  convert hmem using 1
  ext i
  simp [Pi.add_apply, Pi.sub_apply]

omit [Fintype F] [DecidableEq F] in
/-- The base point lies on its affine-plane chart. -/
theorem AffPlane.base_mem {d : ℕ} (p : AffPlane F d) :
    p.mem p.base := by
  refine ⟨0, ?_⟩
  ext i
  simp [AffPlane.pointAt]

omit [Fintype F] [DecidableEq F] in
/-- The first direction step from the base point lies on its affine-plane chart. -/
theorem AffPlane.base_add_dir1_mem {d : ℕ} (p : AffPlane F d) :
    p.mem (p.base + p.dir1) := by
  refine ⟨![1, 0], ?_⟩
  ext i
  simp [AffPlane.pointAt, Pi.add_apply]

omit [Fintype F] [DecidableEq F] in
/-- The second direction step from the base point lies on its affine-plane chart. -/
theorem AffPlane.base_add_dir2_mem {d : ℕ} (p : AffPlane F d) :
    p.mem (p.base + p.dir2) := by
  refine ⟨![0, 1], ?_⟩
  ext i
  simp [AffPlane.pointAt, Pi.add_apply]

omit [DecidableEq F] in
/--
If every point of one affine-plane chart is a point of another, then the first
chart's direction span is contained in the second chart's direction span.
-/
theorem AffPlane.dirSpan_le_of_points_subset {d : ℕ} [DecidableEq (Fin d → F)]
    {p q : AffPlane F d} (hsubset : p.points ⊆ q.points) :
    p.dirSpan ≤ q.dirSpan := by
  have hp0 : p.base ∈ p.points := (AffPlane.mem_points p p.base).mpr p.base_mem
  have hp1 : p.base + p.dir1 ∈ p.points :=
    (AffPlane.mem_points p (p.base + p.dir1)).mpr p.base_add_dir1_mem
  have hp2 : p.base + p.dir2 ∈ p.points :=
    (AffPlane.mem_points p (p.base + p.dir2)).mpr p.base_add_dir2_mem
  have hq0 : q.mem p.base := (AffPlane.mem_points q p.base).mp (hsubset hp0)
  have hq1 : q.mem (p.base + p.dir1) :=
    (AffPlane.mem_points q (p.base + p.dir1)).mp (hsubset hp1)
  have hq2 : q.mem (p.base + p.dir2) :=
    (AffPlane.mem_points q (p.base + p.dir2)).mp (hsubset hp2)
  have hdir1 : p.dir1 ∈ q.dirSpan := by
    have hsub := q.sub_mem_dirSpan_of_mem hq0 hq1
    convert hsub using 1
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  have hdir2 : p.dir2 ∈ q.dirSpan := by
    have hsub := q.sub_mem_dirSpan_of_mem hq0 hq2
    convert hsub using 1
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  rw [AffPlane.dirSpan]
  exact Submodule.span_le.mpr (by
    intro v hv
    simp at hv
    rcases hv with rfl | rfl
    · exact hdir1
    · exact hdir2)

omit [DecidableEq F] in
/-- Affine-plane charts with the same point set have the same direction span. -/
theorem AffPlane.dirSpan_eq_of_points_eq {d : ℕ} [DecidableEq (Fin d → F)]
    {p q : AffPlane F d} (hpoints : p.points = q.points) :
    p.dirSpan = q.dirSpan := by
  apply le_antisymm
  · exact AffPlane.dirSpan_le_of_points_subset (by
      intro x hx
      rw [hpoints] at hx
      exact hx)
  · exact AffPlane.dirSpan_le_of_points_subset (by
      intro x hx
      rw [← hpoints] at hx
      exact hx)

omit [Fintype F] [DecidableEq F] in
/--
Two affine-plane charts with the same direction span and a shared point have
the same underlying point set.  This is the chart-level form of the paper's
geometric-plane extensionality.
-/
theorem AffPlane.mem_iff_of_dirSpan_eq_of_shared_point {d : ℕ}
    {p q : AffPlane F d} {x : Fin d → F}
    (hpx : p.mem x) (hqx : q.mem x) (hspan : p.dirSpan = q.dirSpan) :
    ∀ y : Fin d → F, p.mem y ↔ q.mem y := by
  intro y
  constructor
  · intro hyp
    have hsub : y - x ∈ q.dirSpan := by
      rw [← hspan]
      exact p.sub_mem_dirSpan_of_mem hpx hyp
    exact q.mem_of_sub_mem_dirSpan_of_mem hqx hsub
  · intro hyq
    have hsub : y - x ∈ p.dirSpan := by
      rw [hspan]
      exact q.sub_mem_dirSpan_of_mem hqx hyq
    exact p.mem_of_sub_mem_dirSpan_of_mem hpx hsub

omit [DecidableEq F] in
/--
Finset form of `AffPlane.mem_iff_of_dirSpan_eq_of_shared_point`: charts with a
common point and the same direction span represent the same geometric plane.
-/
theorem AffPlane.points_eq_of_dirSpan_eq_of_shared_point {d : ℕ}
    [DecidableEq (Fin d → F)] {p q : AffPlane F d} {x : Fin d → F}
    (hpx : p.mem x) (hqx : q.mem x) (hspan : p.dirSpan = q.dirSpan) :
    p.points = q.points := by
  ext y
  rw [AffPlane.mem_points, AffPlane.mem_points]
  exact AffPlane.mem_iff_of_dirSpan_eq_of_shared_point hpx hqx hspan y

omit [DecidableEq F] in
/--
If two affine-plane charts with the same direction span intersect in a line,
they are the same geometric plane.
-/
theorem AffPlane.points_eq_of_lineIntersection_of_dirSpan_eq {d : ℕ}
    [DecidableEq (Fin d → F)] {p q : AffPlane F d} {ℓ : AffLine F d}
    (hline : p.lineIntersection q ℓ) (hspan : p.dirSpan = q.dirSpan) :
    p.points = q.points := by
  have hmem : ℓ.mem (ℓ.pointAt 0) := ⟨0, rfl⟩
  have hpx : p.mem (ℓ.pointAt 0) := ((hline.2 (ℓ.pointAt 0)).mp hmem).1
  have hqx : q.mem (ℓ.pointAt 0) := ((hline.2 (ℓ.pointAt 0)).mp hmem).2
  exact AffPlane.points_eq_of_dirSpan_eq_of_shared_point hpx hqx hspan

omit [DecidableEq F] in
/--
If two affine-plane charts with the same direction span intersect by some line,
they are the same geometric plane.
-/
theorem AffPlane.points_eq_of_intersectByLine_of_dirSpan_eq {d : ℕ}
    [DecidableEq (Fin d → F)] {p q : AffPlane F d}
    (hinter : p.intersectByLine q) (hspan : p.dirSpan = q.dirSpan) :
    p.points = q.points := by
  rcases hinter with ⟨ℓ, hline⟩
  exact AffPlane.points_eq_of_lineIntersection_of_dirSpan_eq hline hspan

omit [DecidableEq F] in
/-- A nondegenerate affine plane cannot intersect itself in exactly a line. -/
theorem AffPlane.not_intersectByLine_self_of_indep {d : ℕ}
    [DecidableEq (Fin d → F)] {p : AffPlane F d} (hp : p.Indep) :
    ¬ p.intersectByLine p := by
  rintro ⟨ℓ, hℓ⟩
  have hpoints : ℓ.points = p.points := by
    ext x
    unfold AffLine.points AffPlane.points
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    simpa [AffLine.mem, AffPlane.mem] using hℓ.2 x
  have hline_card : ℓ.points.card = Fintype.card F :=
    AffLine.points_card_eq_of_nondegenerate ℓ hℓ.1
  have hplane_card : p.points.card = Fintype.card F ^ 2 :=
    AffPlane.points_card_eq_of_indep p hp
  have hcard : Fintype.card F = Fintype.card F ^ 2 := by
    calc
      Fintype.card F = ℓ.points.card := hline_card.symm
      _ = p.points.card := by rw [hpoints]
      _ = Fintype.card F ^ 2 := hplane_card
  have hcardR : (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ 2 := by
    exact_mod_cast hcard
  have hF_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  nlinarith

/--
Direction classes for genuine paper planes: two-dimensional linear subspaces of
the ambient affine space.  In the RS97 `S₂` sampler, a stack is a fiber over one
of these directions.
-/
abbrev RS97PlaneDirection (F : Type*) [Field F] (d : ℕ) :=
  {W : Submodule F (Fin d → F) // Module.finrank F W = 2}

namespace RS97PlaneDirection

noncomputable instance instFintype {d : ℕ} : Fintype (RS97PlaneDirection F d) := by
  classical
  let V := Fin d → F
  let carrier : RS97PlaneDirection F d → Finset V := fun D =>
    (Finset.univ : Finset V).filter (fun x => x ∈ (D : Submodule F V))
  exact Fintype.ofInjective carrier (by
    intro D E hDE
    apply Subtype.ext
    ext x
    have hx := congrArg (fun s : Finset V => x ∈ s) hDE
    simpa [carrier] using hx)

instance instDecidableEq {d : ℕ} : DecidableEq (RS97PlaneDirection F d) := by
  classical
  infer_instance

omit [Fintype F] [DecidableEq F] in
/--
In `F³`, quotienting by a paper plane direction leaves a one-dimensional
offset space: this is the finite stack coordinate.
-/
theorem finrank_quotient_dim3 (D : RS97PlaneDirection F 3) :
    Module.finrank F ((Fin 3 → F) ⧸ (D : Submodule F (Fin 3 → F))) = 1 := by
  have hsum :=
    Submodule.finrank_quotient_add_finrank (D : Submodule F (Fin 3 → F))
  have hambient : Module.finrank F (Fin 3 → F) = 3 := by
    simp
  have hD : Module.finrank F (D : Submodule F (Fin 3 → F)) = 2 := D.property
  omega

omit [Fintype F] [DecidableEq F] in
/-- A one-parameter family of plane directions in `F³`, used to count directions. -/
noncomputable def zSlopeDirection (a : F) : RS97PlaneDirection F 3 :=
  let p : AffPlane F 3 :=
    { base := 0
      dir1 := ![1, 0, a]
      dir2 := ![0, 1, 0] }
  ⟨p.dirSpan, by
    have hp : p.Indep := by
      intro s t h
      have h0 := h 0
      have h1 := h 1
      simp [p] at h0 h1
      exact ⟨h0, h1⟩
    exact p.dirSpan_finrank_eq_of_indep hp⟩

omit [Fintype F] [DecidableEq F] in
theorem zSlopeDirection_injective :
    Function.Injective (zSlopeDirection (F := F)) := by
  intro a b hdir
  let va : Fin 3 → F := ![1, 0, a]
  let vb : Fin 3 → F := ![1, 0, b]
  let ey : Fin 3 → F := ![0, 1, 0]
  have hmem_a :
      va ∈ (zSlopeDirection (F := F) a : Submodule F (Fin 3 → F)) := by
    change va ∈ Submodule.span F ({va, ey} : Set (Fin 3 → F))
    exact Submodule.subset_span (by simp [va])
  have hmem_b :
      va ∈ (zSlopeDirection (F := F) b : Submodule F (Fin 3 → F)) := by
    simpa [hdir] using hmem_a
  change va ∈ Submodule.span F ({vb, ey} : Set (Fin 3 → F)) at hmem_b
  rw [Submodule.mem_span_pair] at hmem_b
  rcases hmem_b with ⟨s, t, hst⟩
  have h0 := congrFun hst 0
  have h2 := congrFun hst 2
  simp [va, vb, ey] at h0 h2
  rw [h0] at h2
  simpa using h2.symm

omit [Fintype F] [DecidableEq F] in
instance instNonemptyDim3 : Nonempty (RS97PlaneDirection F 3) :=
  ⟨zSlopeDirection (F := F) 0⟩

omit [DecidableEq F] in
/-- There are at least `|F|` distinct two-dimensional directions in `F³`. -/
theorem card_le_card_dim3 :
    Fintype.card F ≤ Fintype.card (RS97PlaneDirection F 3) := by
  classical
  exact Fintype.card_le_of_injective (zSlopeDirection (F := F))
    (zSlopeDirection_injective (F := F))

end RS97PlaneDirection

namespace RS97PlaneSet

/-- The chosen chart has the same direction span as any chart representing the same plane set. -/
theorem chart_dirSpan_eq_of_points {d : ℕ} {P : RS97PlaneSet F d} {p : RS97Plane F d}
    (hpoints : (p : AffPlane F d).points = P.1) :
    (P.chart : AffPlane F d).dirSpan = (p : AffPlane F d).dirSpan :=
  AffPlane.dirSpan_eq_of_points_eq (by rw [P.chart_points, hpoints])

/-- Direction span of a linearly transformed geometric paper plane. -/
theorem chart_dirSpan_mapLinearEquiv {d : ℕ} (P : RS97PlaneSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    ((mapLinearEquiv P φ).chart : AffPlane F d).dirSpan =
      Submodule.map (φ : (Fin d → F) →ₗ[F] (Fin d → F))
        (P.chart : AffPlane F d).dirSpan := by
  rw [chart_dirSpan_eq_of_points
    (P := mapLinearEquiv P φ) (p := RS97Plane.mapLinearEquiv P.chart φ) rfl]
  exact AffPlane.dirSpan_mapLinearEquiv (P.chart : AffPlane F d) φ

/-- The genuine direction class of a paper plane. -/
noncomputable def direction {d : ℕ} (P : RS97PlaneSet F d) :
    RS97PlaneDirection F d :=
  ⟨(P.chart : AffPlane F d).dirSpan, RS97Plane.dirSpan_finrank P.chart⟩

@[simp]
theorem direction_val {d : ℕ} (P : RS97PlaneSet F d) :
    ((direction P : RS97PlaneDirection F d) : Submodule F (Fin d → F)) =
      (P.chart : AffPlane F d).dirSpan :=
  rfl

/-- Equality of paper-plane directions is equality of chart direction spans. -/
theorem direction_eq_iff_chart_dirSpan_eq {d : ℕ} {P Q : RS97PlaneSet F d} :
    direction P = direction Q ↔
      (P.chart : AffPlane F d).dirSpan = (Q.chart : AffPlane F d).dirSpan := by
  constructor
  · intro h
    simpa using congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem direction_eq_of_chart_dirSpan_eq {d : ℕ} {P Q : RS97PlaneSet F d}
    (hspan : (P.chart : AffPlane F d).dirSpan = (Q.chart : AffPlane F d).dirSpan) :
    direction P = direction Q :=
  direction_eq_iff_chart_dirSpan_eq.mpr hspan

theorem chart_dirSpan_eq_direction {d : ℕ} (P : RS97PlaneSet F d) :
    (P.chart : AffPlane F d).dirSpan =
      (direction P : Submodule F (Fin d → F)) :=
  rfl

/-- Direction span of a linearly transformed paper plane, as a direction class. -/
theorem direction_mapLinearEquiv {d : ℕ} (P : RS97PlaneSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    ((direction (mapLinearEquiv P φ) : RS97PlaneDirection F d) :
        Submodule F (Fin d → F)) =
      Submodule.map (φ : (Fin d → F) →ₗ[F] (Fin d → F))
        (direction P : Submodule F (Fin d → F)) := by
  exact chart_dirSpan_mapLinearEquiv P φ

omit [Fintype F] [DecidableEq F] in
/-- The normalized `x = a` stack plane is a genuine paper plane. -/
theorem xStackPlane_indep (a : F) :
    (PCP.RazSafra.xStackPlane (F := F) a).Indep := by
  intro s t h
  have h1 := h 1
  have h2 := h 2
  simp [PCP.RazSafra.xStackPlane] at h1 h2
  exact ⟨h1, h2⟩

omit [Fintype F] [DecidableEq F] in
/-- The normalized `y = b` stack plane is a genuine paper plane. -/
theorem yStackPlane_indep (b : F) :
    (PCP.RazSafra.yStackPlane (F := F) b).Indep := by
  intro s t h
  have h0 := h 0
  have h2 := h 2
  simp [PCP.RazSafra.yStackPlane] at h0 h2
  exact ⟨h0, h2⟩

/-- The paper-plane-set element represented by the normalized plane `x = a`. -/
def xStackPlaneSet (a : F) : RS97PlaneSet F 3 :=
  ⟨(PCP.RazSafra.xStackPlane (F := F) a).points,
    ⟨⟨PCP.RazSafra.xStackPlane (F := F) a, xStackPlane_indep a⟩, rfl⟩⟩

/-- The paper-plane-set element represented by the normalized plane `y = b`. -/
def yStackPlaneSet (b : F) : RS97PlaneSet F 3 :=
  ⟨(PCP.RazSafra.yStackPlane (F := F) b).points,
    ⟨⟨PCP.RazSafra.yStackPlane (F := F) b, yStackPlane_indep b⟩, rfl⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- Membership in the normalized plane `x = a` is exactly first coordinate `a`. -/
theorem xStackPlane_mem_iff_coord0 (a : F) (x : Fin 3 → F) :
    (PCP.RazSafra.xStackPlane (F := F) a).mem x ↔ x 0 = a := by
  constructor
  · rintro ⟨st, hst⟩
    have h0 := congrFun hst 0
    simpa [PCP.RazSafra.xStackPlane, AffPlane.pointAt] using h0.symm
  · intro hx
    refine ⟨![x 1, x 2], ?_⟩
    ext i
    fin_cases i <;> simp [PCP.RazSafra.xStackPlane, AffPlane.pointAt, hx]

omit [Fintype F] [DecidableEq F] in
/-- Membership in the normalized plane `y = b` is exactly second coordinate `b`. -/
theorem yStackPlane_mem_iff_coord1 (b : F) (x : Fin 3 → F) :
    (PCP.RazSafra.yStackPlane (F := F) b).mem x ↔ x 1 = b := by
  constructor
  · rintro ⟨st, hst⟩
    have h1 := congrFun hst 1
    simpa [PCP.RazSafra.yStackPlane, AffPlane.pointAt] using h1.symm
  · intro hx
    refine ⟨![x 0, x 2], ?_⟩
    ext i
    fin_cases i <;> simp [PCP.RazSafra.yStackPlane, AffPlane.pointAt, hx]

omit [Fintype F] [DecidableEq F] in
theorem xStackPlane_dirSpan_eq (a : F) :
    (PCP.RazSafra.xStackPlane (F := F) a).dirSpan =
      (PCP.RazSafra.xStackPlane (F := F) 0).dirSpan := by
  simp [PCP.RazSafra.xStackPlane, AffPlane.dirSpan]

omit [Fintype F] [DecidableEq F] in
theorem yStackPlane_dirSpan_eq (b : F) :
    (PCP.RazSafra.yStackPlane (F := F) b).dirSpan =
      (PCP.RazSafra.yStackPlane (F := F) 0).dirSpan := by
  simp [PCP.RazSafra.yStackPlane, AffPlane.dirSpan]

/-- The normalized `x`-stack direction, i.e. the direction of planes `x = a`. -/
noncomputable def xStackDirection : RS97PlaneDirection F 3 :=
  ⟨(PCP.RazSafra.xStackPlane (F := F) 0).dirSpan,
    RS97Plane.dirSpan_finrank
      ⟨PCP.RazSafra.xStackPlane (F := F) 0, xStackPlane_indep 0⟩⟩

/-- The normalized `y`-stack direction, i.e. the direction of planes `y = b`. -/
noncomputable def yStackDirection : RS97PlaneDirection F 3 :=
  ⟨(PCP.RazSafra.yStackPlane (F := F) 0).dirSpan,
    RS97Plane.dirSpan_finrank
      ⟨PCP.RazSafra.yStackPlane (F := F) 0, yStackPlane_indep 0⟩⟩

theorem xStackPlaneSet_direction (a : F) :
    direction (xStackPlaneSet (F := F) a) = xStackDirection (F := F) := by
  apply Subtype.ext
  change ((direction (xStackPlaneSet (F := F) a) : RS97PlaneDirection F 3) :
      Submodule F (Fin 3 → F)) =
    (PCP.RazSafra.xStackPlane (F := F) 0).dirSpan
  rw [direction_val]
  rw [chart_dirSpan_eq_of_points (P := xStackPlaneSet (F := F) a)
    (p := ⟨PCP.RazSafra.xStackPlane (F := F) a, xStackPlane_indep a⟩) rfl]
  exact xStackPlane_dirSpan_eq a

theorem yStackPlaneSet_direction (b : F) :
    direction (yStackPlaneSet (F := F) b) = yStackDirection (F := F) := by
  apply Subtype.ext
  change ((direction (yStackPlaneSet (F := F) b) : RS97PlaneDirection F 3) :
      Submodule F (Fin 3 → F)) =
    (PCP.RazSafra.yStackPlane (F := F) 0).dirSpan
  rw [direction_val]
  rw [chart_dirSpan_eq_of_points (P := yStackPlaneSet (F := F) b)
    (p := ⟨PCP.RazSafra.yStackPlane (F := F) b, yStackPlane_indep b⟩) rfl]
  exact yStackPlane_dirSpan_eq b

omit [Fintype F] [DecidableEq F] in
theorem xStackDirection_ne_yStackDirection :
    xStackDirection (F := F) ≠ yStackDirection (F := F) := by
  intro hxy
  let e0 : Fin 3 → F := ![1, 0, 0]
  have he0_y :
      e0 ∈ (yStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
    change e0 ∈ (PCP.RazSafra.yStackPlane (F := F) 0).dirSpan
    rw [PCP.RazSafra.yStackPlane, AffPlane.dirSpan]
    exact Submodule.subset_span (by simp [e0])
  have he0_x :
      e0 ∈ (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
    rwa [hxy]
  change e0 ∈ (PCP.RazSafra.xStackPlane (F := F) 0).dirSpan at he0_x
  rw [PCP.RazSafra.xStackPlane, AffPlane.dirSpan, Submodule.mem_span_pair] at he0_x
  rcases he0_x with ⟨s, t, hst⟩
  have h0 := congrFun hst 0
  simp [e0] at h0

/--
A paper plane with the normalized `x`-stack direction is exactly one of the
coordinate planes `x = a`.
-/
theorem exists_eq_xStackPlaneSet_of_direction_eq_xStackDirection
    {P : RS97PlaneSet F 3}
    (hdir : direction P = xStackDirection (F := F)) :
    ∃ a : F, P = xStackPlaneSet (F := F) a := by
  let a : F := (P.chart : AffPlane F 3).base 0
  refine ⟨a, ?_⟩
  apply Subtype.ext
  rw [← P.chart_points]
  change (P.chart : AffPlane F 3).points =
    (PCP.RazSafra.xStackPlane (F := F) a).points
  have hPspan :
      (P.chart : AffPlane F 3).dirSpan =
        (PCP.RazSafra.xStackPlane (F := F) a).dirSpan := by
    have hx0 :
        ((xStackDirection (F := F) : RS97PlaneDirection F 3) :
            Submodule F (Fin 3 → F)) =
          (PCP.RazSafra.xStackPlane (F := F) 0).dirSpan := by
      rfl
    calc
      (P.chart : AffPlane F 3).dirSpan
          = (direction P : Submodule F (Fin 3 → F)) := rfl
      _ = (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
            rw [hdir]
      _ = (PCP.RazSafra.xStackPlane (F := F) 0).dirSpan := hx0
      _ = (PCP.RazSafra.xStackPlane (F := F) a).dirSpan :=
            (xStackPlane_dirSpan_eq a).symm
  have hxmem :
      (PCP.RazSafra.xStackPlane (F := F) a).mem (P.chart : AffPlane F 3).base := by
    refine ⟨![(P.chart : AffPlane F 3).base 1, (P.chart : AffPlane F 3).base 2], ?_⟩
    ext i
    fin_cases i <;> simp [PCP.RazSafra.xStackPlane, AffPlane.pointAt, a]
  have hpoints :
      (P.chart : AffPlane F 3).points =
        (PCP.RazSafra.xStackPlane (F := F) a).points :=
    AffPlane.points_eq_of_dirSpan_eq_of_shared_point
      (P.chart : AffPlane F 3).base_mem hxmem hPspan
  exact hpoints

/--
A paper plane with the normalized `y`-stack direction is exactly one of the
coordinate planes `y = b`.
-/
theorem exists_eq_yStackPlaneSet_of_direction_eq_yStackDirection
    {P : RS97PlaneSet F 3}
    (hdir : direction P = yStackDirection (F := F)) :
    ∃ b : F, P = yStackPlaneSet (F := F) b := by
  let b : F := (P.chart : AffPlane F 3).base 1
  refine ⟨b, ?_⟩
  apply Subtype.ext
  rw [← P.chart_points]
  change (P.chart : AffPlane F 3).points =
    (PCP.RazSafra.yStackPlane (F := F) b).points
  have hPspan :
      (P.chart : AffPlane F 3).dirSpan =
        (PCP.RazSafra.yStackPlane (F := F) b).dirSpan := by
    have hy0 :
        ((yStackDirection (F := F) : RS97PlaneDirection F 3) :
            Submodule F (Fin 3 → F)) =
          (PCP.RazSafra.yStackPlane (F := F) 0).dirSpan := by
      rfl
    calc
      (P.chart : AffPlane F 3).dirSpan
          = (direction P : Submodule F (Fin 3 → F)) := rfl
      _ = (yStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
            rw [hdir]
      _ = (PCP.RazSafra.yStackPlane (F := F) 0).dirSpan := hy0
      _ = (PCP.RazSafra.yStackPlane (F := F) b).dirSpan :=
            (yStackPlane_dirSpan_eq b).symm
  have hymem :
      (PCP.RazSafra.yStackPlane (F := F) b).mem (P.chart : AffPlane F 3).base := by
    refine ⟨![(P.chart : AffPlane F 3).base 0, (P.chart : AffPlane F 3).base 2], ?_⟩
    ext i
    fin_cases i <;> simp [PCP.RazSafra.yStackPlane, AffPlane.pointAt, b]
  have hpoints :
      (P.chart : AffPlane F 3).points =
        (PCP.RazSafra.yStackPlane (F := F) b).points :=
    AffPlane.points_eq_of_dirSpan_eq_of_shared_point
      (P.chart : AffPlane F 3).base_mem hymem hPspan
  exact hpoints

/-- The `x`-coordinate parameter of a normalized `x = const` stack plane. -/
noncomputable def xStackCoord (P : RS97PlaneSet F 3) : F :=
  (P.chart : AffPlane F 3).base 0

/-- The `y`-coordinate parameter of a normalized `y = const` stack plane. -/
noncomputable def yStackCoord (P : RS97PlaneSet F 3) : F :=
  (P.chart : AffPlane F 3).base 1

theorem eq_xStackPlaneSet_xStackCoord_of_direction_eq_xStackDirection
    {P : RS97PlaneSet F 3}
    (hdir : direction P = xStackDirection (F := F)) :
    P = xStackPlaneSet (F := F) (xStackCoord P) := by
  rcases exists_eq_xStackPlaneSet_of_direction_eq_xStackDirection hdir with ⟨a, hP⟩
  have hcoord : xStackCoord P = a := by
    let x : Fin 3 → F := (P.chart : AffPlane F 3).base
    have hbase_mem : x ∈ P.1 := by
      rw [← P.chart_points, AffPlane.mem_points]
      exact (P.chart : AffPlane F 3).base_mem
    rw [hP] at hbase_mem
    change x ∈ (PCP.RazSafra.xStackPlane (F := F) a).points at hbase_mem
    have hmem :
        (PCP.RazSafra.xStackPlane (F := F) a).mem x :=
      (AffPlane.mem_points (PCP.RazSafra.xStackPlane (F := F) a)
        x).mp hbase_mem
    exact xStackPlane_mem_iff_coord0 a (P.chart : AffPlane F 3).base |>.mp hmem
  rw [hcoord]
  exact hP

theorem eq_yStackPlaneSet_yStackCoord_of_direction_eq_yStackDirection
    {P : RS97PlaneSet F 3}
    (hdir : direction P = yStackDirection (F := F)) :
    P = yStackPlaneSet (F := F) (yStackCoord P) := by
  rcases exists_eq_yStackPlaneSet_of_direction_eq_yStackDirection hdir with ⟨b, hP⟩
  have hcoord : yStackCoord P = b := by
    let x : Fin 3 → F := (P.chart : AffPlane F 3).base
    have hbase_mem : x ∈ P.1 := by
      rw [← P.chart_points, AffPlane.mem_points]
      exact (P.chart : AffPlane F 3).base_mem
    rw [hP] at hbase_mem
    change x ∈ (PCP.RazSafra.yStackPlane (F := F) b).points at hbase_mem
    have hmem :
        (PCP.RazSafra.yStackPlane (F := F) b).mem x :=
      (AffPlane.mem_points (PCP.RazSafra.yStackPlane (F := F) b)
        x).mp hbase_mem
    exact yStackPlane_mem_iff_coord1 b (P.chart : AffPlane F 3).base |>.mp hmem
  rw [hcoord]
  exact hP

/-- Coordinate set of a normalized `x = const` stack. -/
noncomputable def xStackCoordSet (X : Finset (RS97PlaneSet F 3)) : Finset F :=
  X.image xStackCoord

/-- Coordinate set of a normalized `y = const` stack. -/
noncomputable def yStackCoordSet (X : Finset (RS97PlaneSet F 3)) : Finset F :=
  X.image yStackCoord

theorem xStackCoordSet_card_eq_of_direction
    {X : Finset (RS97PlaneSet F 3)}
    (hX : ∀ P ∈ X, direction P = xStackDirection (F := F)) :
    (xStackCoordSet X).card = X.card := by
  classical
  unfold xStackCoordSet
  have hinj : Set.InjOn xStackCoord (↑X : Set (RS97PlaneSet F 3)) := by
    intro P hP Q hQ hcoord
    have hPeq := eq_xStackPlaneSet_xStackCoord_of_direction_eq_xStackDirection (hX P hP)
    have hQeq := eq_xStackPlaneSet_xStackCoord_of_direction_eq_xStackDirection (hX Q hQ)
    calc
      P = xStackPlaneSet (F := F) (xStackCoord P) := hPeq
      _ = xStackPlaneSet (F := F) (xStackCoord Q) := by rw [hcoord]
      _ = Q := hQeq.symm
  exact Finset.card_image_of_injOn hinj

theorem yStackCoordSet_card_eq_of_direction
    {X : Finset (RS97PlaneSet F 3)}
    (hX : ∀ P ∈ X, direction P = yStackDirection (F := F)) :
    (yStackCoordSet X).card = X.card := by
  classical
  unfold yStackCoordSet
  have hinj : Set.InjOn yStackCoord (↑X : Set (RS97PlaneSet F 3)) := by
    intro P hP Q hQ hcoord
    have hPeq := eq_yStackPlaneSet_yStackCoord_of_direction_eq_yStackDirection (hX P hP)
    have hQeq := eq_yStackPlaneSet_yStackCoord_of_direction_eq_yStackDirection (hX Q hQ)
    calc
      P = yStackPlaneSet (F := F) (yStackCoord P) := hPeq
      _ = yStackPlaneSet (F := F) (yStackCoord Q) := by rw [hcoord]
      _ = Q := hQeq.symm
  exact Finset.card_image_of_injOn hinj

@[simp]
theorem mem_xStackCoordSet {X : Finset (RS97PlaneSet F 3)} {a : F} :
    a ∈ xStackCoordSet X ↔ ∃ P ∈ X, xStackCoord P = a := by
  simp [xStackCoordSet]

@[simp]
theorem mem_yStackCoordSet {X : Finset (RS97PlaneSet F 3)} {b : F} :
    b ∈ yStackCoordSet X ↔ ∃ P ∈ X, yStackCoord P = b := by
  simp [yStackCoordSet]

/-- A direction stack inside a family of paper planes. -/
def directionFiber {d : ℕ} (Y : Finset (RS97PlaneSet F d))
    (D : RS97PlaneDirection F d) : Finset (RS97PlaneSet F d) :=
  Y.filter (fun P => direction P = D)

@[simp]
theorem mem_directionFiber {d : ℕ} {Y : Finset (RS97PlaneSet F d)}
    {D : RS97PlaneDirection F d} {P : RS97PlaneSet F d} :
    P ∈ directionFiber Y D ↔ P ∈ Y ∧ direction P = D := by
  simp [directionFiber]

theorem directionFiber_subset {d : ℕ} (Y : Finset (RS97PlaneSet F d))
    (D : RS97PlaneDirection F d) :
    directionFiber Y D ⊆ Y := by
  intro P hP
  exact (mem_directionFiber.mp hP).1

theorem direction_eq_of_mem_directionFiber {d : ℕ} {Y : Finset (RS97PlaneSet F d)}
    {D : RS97PlaneDirection F d} {P : RS97PlaneSet F d}
    (hP : P ∈ directionFiber Y D) :
    direction P = D :=
  (mem_directionFiber.mp hP).2

/-- The normalized `x = const` planes are distinct. -/
theorem xStackPlaneSet_injective :
    Function.Injective (xStackPlaneSet (F := F)) := by
  intro a b hab
  let x : Fin 3 → F := ![a, 0, 0]
  have hx_a : x ∈ (xStackPlaneSet (F := F) a).1 := by
    change x ∈ (PCP.RazSafra.xStackPlane (F := F) a).points
    rw [AffPlane.mem_points]
    exact (xStackPlane_mem_iff_coord0 (F := F) a x).mpr (by simp [x])
  have hx_b : x ∈ (xStackPlaneSet (F := F) b).1 := by
    simpa [hab] using hx_a
  change x ∈ (PCP.RazSafra.xStackPlane (F := F) b).points at hx_b
  have hx_mem :
      (PCP.RazSafra.xStackPlane (F := F) b).mem x :=
    (AffPlane.mem_points (PCP.RazSafra.xStackPlane (F := F) b) x).mp hx_b
  have hxb := (xStackPlane_mem_iff_coord0 (F := F) b x).mp hx_mem
  simpa [x] using hxb

/-- The full normalized `x`-direction stack has exactly `|F|` planes. -/
theorem directionFiber_univ_xStackDirection_card :
    (directionFiber (Finset.univ : Finset (RS97PlaneSet F 3))
      (xStackDirection (F := F))).card = Fintype.card F := by
  classical
  have hfiber :
      directionFiber (Finset.univ : Finset (RS97PlaneSet F 3))
          (xStackDirection (F := F)) =
        (Finset.univ : Finset F).image (xStackPlaneSet (F := F)) := by
    ext P
    constructor
    · intro hP
      have hdir := direction_eq_of_mem_directionFiber hP
      rcases exists_eq_xStackPlaneSet_of_direction_eq_xStackDirection
        (F := F) hdir with ⟨a, rfl⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    · intro hP
      rcases Finset.mem_image.mp hP with ⟨a, _ha, rfl⟩
      rw [mem_directionFiber]
      exact ⟨Finset.mem_univ _, xStackPlaneSet_direction (F := F) a⟩
  rw [hfiber]
  exact Finset.card_image_of_injective (Finset.univ : Finset F)
    (xStackPlaneSet_injective (F := F))

/-- Every full direction fiber in the genuine `S₂` plane space has `|F|` offsets. -/
theorem directionFiber_univ_card_eq_cardF_dim3
    (D : RS97PlaneDirection F 3) :
    (directionFiber (Finset.univ : Finset (RS97PlaneSet F 3)) D).card =
      Fintype.card F := by
  classical
  have hfr :
      Module.finrank F (D : Submodule F (Fin 3 → F)) =
        Module.finrank F
          (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
    rw [D.property, (xStackDirection (F := F)).property]
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_map_eq_of_finrank_eq (K := F)
    (D : Submodule F (Fin 3 → F))
    (xStackDirection (F := F) : Submodule F (Fin 3 → F)) hfr
  have hcard :
      (directionFiber (Finset.univ : Finset (RS97PlaneSet F 3)) D).card =
        (directionFiber (Finset.univ : Finset (RS97PlaneSet F 3))
          (xStackDirection (F := F))).card := by
    apply Finset.card_equiv (mapLinearEquivEquiv (F := F) φ)
    intro P
    constructor
    · intro hP
      rw [mem_directionFiber] at hP ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      change ((direction (mapLinearEquiv P φ) : RS97PlaneDirection F 3) :
          Submodule F (Fin 3 → F)) =
        (xStackDirection (F := F) : Submodule F (Fin 3 → F))
      rw [direction_mapLinearEquiv, hP.2, hφ]
    · intro hP
      rw [mem_directionFiber] at hP ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      have hmap :
          Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
              (direction P : Submodule F (Fin 3 → F)) =
            Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
              (D : Submodule F (Fin 3 → F)) := by
        have hmapped :
            ((direction (mapLinearEquiv P φ) : RS97PlaneDirection F 3) :
                Submodule F (Fin 3 → F)) =
              (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
          change ((direction ((mapLinearEquivEquiv (F := F) φ) P) :
              RS97PlaneDirection F 3) : Submodule F (Fin 3 → F)) =
            (xStackDirection (F := F) : Submodule F (Fin 3 → F))
          exact congrArg Subtype.val hP.2
        calc
          Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
              (direction P : Submodule F (Fin 3 → F))
              = ((direction (mapLinearEquiv P φ) : RS97PlaneDirection F 3) :
                  Submodule F (Fin 3 → F)) :=
                (direction_mapLinearEquiv (F := F) P φ).symm
          _ = (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := hmapped
          _ = Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
                (D : Submodule F (Fin 3 → F)) := hφ.symm
      exact LinearMap.map_injective
        (LinearMap.ker_eq_bot_of_injective
          (f := (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))) φ.injective)
        hmap
  rw [hcard, directionFiber_univ_xStackDirection_card]

theorem directionFiber_card_le_cardF_dim3
    (Y : Finset (RS97PlaneSet F 3)) (D : RS97PlaneDirection F 3) :
    (directionFiber Y D).card ≤ Fintype.card F := by
  classical
  calc
    (directionFiber Y D).card ≤
        (directionFiber (Finset.univ : Finset (RS97PlaneSet F 3)) D).card := by
          apply Finset.card_le_card
          intro P hP
          rw [mem_directionFiber] at hP ⊢
          exact ⟨Finset.mem_univ P, hP.2⟩
    _ = Fintype.card F := directionFiber_univ_card_eq_cardF_dim3 (F := F) D

theorem sum_directionFiber_card_eq {d : ℕ}
    (Y : Finset (RS97PlaneSet F d)) :
    (∑ D : RS97PlaneDirection F d, (directionFiber Y D).card) = Y.card := by
  classical
  calc
    (∑ D : RS97PlaneDirection F d, (directionFiber Y D).card)
        = ∑ D : RS97PlaneDirection F d, ∑ P ∈ Y,
            if direction P = D then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro D _hD
          rw [directionFiber, Finset.card_filter]
    _ = ∑ P ∈ Y, ∑ D : RS97PlaneDirection F d,
          if direction P = D then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ P ∈ Y, 1 := by
          apply Finset.sum_congr rfl
          intro P _hP
          simp
    _ = Y.card := by
          simp

omit [Field F] [Fintype F] [DecidableEq F] in
/--
Finite Cauchy-Schwarz for the ordered complete multipartite graph: the
off-diagonal-direction cross mass is at most the `(M-1)/M` fraction of the
square of the total mass.
-/
theorem sum_mul_sum_erase_le_card_sub_one_div_card_mul_sq_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ι → ℝ) :
    (∑ i : ι, ∑ j ∈ (Finset.univ.erase i), a i * a j) ≤
      (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) *
        (∑ i : ι, a i) ^ (2 : ℕ) := by
  classical
  let S : ℝ := ∑ i : ι, a i
  let Q : ℝ := ∑ i : ι, a i ^ (2 : ℕ)
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card ι)
  have hinner : ∀ i : ι, (∑ j ∈ (Finset.univ.erase i), a j) = S - a i := by
    intro i
    have hsum :
        (∑ j ∈ (Finset.univ.erase i), a j) + a i = S := by
      change (∑ j ∈ (Finset.univ.erase i), a j) + a i = ∑ j : ι, a j
      exact Finset.sum_erase_add _ (Finset.mem_univ i) (f := a)
    linarith
  have hcross :
      (∑ i : ι, ∑ j ∈ (Finset.univ.erase i), a i * a j) =
        S ^ (2 : ℕ) - Q := by
    calc
      (∑ i : ι, ∑ j ∈ (Finset.univ.erase i), a i * a j)
          = ∑ i : ι, a i * (∑ j ∈ (Finset.univ.erase i), a j) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [Finset.mul_sum]
      _ = ∑ i : ι, a i * (S - a i) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [hinner]
      _ = S ^ (2 : ℕ) - Q := by
            simp only [S, Q, pow_two, mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hcs : S ^ (2 : ℕ) ≤ (Fintype.card ι : ℝ) * Q := by
    simpa [S, Q] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := a))
  have hsq_div_le : S ^ (2 : ℕ) / (Fintype.card ι : ℝ) ≤ Q := by
    rw [div_le_iff₀ hcard_pos]
    nlinarith [hcs]
  rw [hcross]
  have hrewrite :
      (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) *
          S ^ (2 : ℕ) =
        S ^ (2 : ℕ) - S ^ (2 : ℕ) / (Fintype.card ι : ℝ) := by
    field_simp [ne_of_gt hcard_pos]
  rw [hrewrite]
  linarith

/-- Cardinality of the genuine `S₂` plane sampler by direction and offset. -/
theorem card_eq_direction_card_mul_cardF_dim3 :
    Fintype.card (RS97PlaneSet F 3) =
      Fintype.card (RS97PlaneDirection F 3) * Fintype.card F := by
  classical
  calc
    Fintype.card (RS97PlaneSet F 3)
        = (∑ D : RS97PlaneDirection F 3,
            (directionFiber (Finset.univ : Finset (RS97PlaneSet F 3)) D).card) := by
          rw [sum_directionFiber_card_eq, Finset.card_univ]
    _ = ∑ _D : RS97PlaneDirection F 3, Fintype.card F := by
          apply Finset.sum_congr rfl
          intro D _hD
          rw [directionFiber_univ_card_eq_cardF_dim3]
    _ = Fintype.card (RS97PlaneDirection F 3) * Fintype.card F := by
          simp [Finset.sum_const]

/-- Cardinality of the ordered cross-direction pair sampler on genuine
three-dimensional paper planes. -/
theorem direction_ne_plane_pair_card_dim3 :
    ((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
        (fun pq => direction pq.1 ≠ direction pq.2)).card =
      Fintype.card (RS97PlaneDirection F 3) *
        (Fintype.card (RS97PlaneDirection F 3) - 1) * Fintype.card F ^ 2 := by
  classical
  let Plane := RS97PlaneSet F 3
  let Dir := RS97PlaneDirection F 3
  let pairDir : Plane × Plane → Dir × Dir := fun pq => (direction pq.1, direction pq.2)
  have hfiber : ∀ ij : Dir × Dir,
      (((Finset.univ : Finset (Plane × Plane)).filter
          (fun pq => direction pq.1 ≠ direction pq.2)).filter
          (fun pq => pairDir pq = ij)).card =
        if ij.1 ≠ ij.2 then Fintype.card F ^ 2 else 0 := by
    intro ij
    by_cases hne : ij.1 ≠ ij.2
    · have hset :
          ((Finset.univ : Finset (Plane × Plane)).filter
              (fun pq => direction pq.1 ≠ direction pq.2)).filter
              (fun pq => pairDir pq = ij) =
            (directionFiber (Finset.univ : Finset Plane) ij.1) ×ˢ
              (directionFiber (Finset.univ : Finset Plane) ij.2) := by
        ext pq
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          mem_directionFiber, mem_directionFiber]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hpq
          exact ⟨congrArg Prod.fst hpq.2, congrArg Prod.snd hpq.2⟩
        · intro hpq
          constructor
          · intro hsame
            exact hne (by
              rw [← hpq.1, ← hpq.2]
              exact hsame)
          · exact Prod.ext hpq.1 hpq.2
      rw [ite_eq_left hne, hset]
      have hprod :
          ((directionFiber (Finset.univ : Finset Plane) ij.1) ×ˢ
            (directionFiber (Finset.univ : Finset Plane) ij.2)).card =
            (directionFiber (Finset.univ : Finset Plane) ij.1).card *
              (directionFiber (Finset.univ : Finset Plane) ij.2).card :=
        Finset.card_product _ _
      rw [hprod, directionFiber_univ_card_eq_cardF_dim3,
        directionFiber_univ_card_eq_cardF_dim3, pow_two]
    · have hset :
          ((Finset.univ : Finset (Plane × Plane)).filter
              (fun pq => direction pq.1 ≠ direction pq.2)).filter
              (fun pq => pairDir pq = ij) = ∅ := by
        ext pq
        rw [Finset.mem_filter, Finset.mem_filter]
        simp
        intro hcross hpair
        have heq : ij.1 = ij.2 := of_not_not hne
        have hfst : direction pq.1 = ij.1 := by
          simpa [pairDir] using congrArg Prod.fst hpair
        have hsnd : direction pq.2 = ij.2 := by
          simpa [pairDir] using congrArg Prod.snd hpair
        exact hcross (by
          rw [hfst, hsnd, heq])
      rw [ite_eq_right hne, hset]
      simp
  have hsum :
      ((Finset.univ : Finset (Plane × Plane)).filter
          (fun pq => direction pq.1 ≠ direction pq.2)).card =
        ∑ ij : Dir × Dir, if ij.1 ≠ ij.2 then Fintype.card F ^ 2 else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Plane × Plane)).filter
        (fun pq => direction pq.1 ≠ direction pq.2))
      (f := pairDir) (t := Finset.univ)
      (H := fun pq _hpq => Finset.mem_univ (pairDir pq))]
    apply Finset.sum_congr rfl
    intro ij _hij
    exact hfiber ij
  rw [hsum]
  have hinner : ∀ D : Dir,
      (∑ E : Dir, if D ≠ E then Fintype.card F ^ 2 else 0) =
        (Fintype.card Dir - 1) * Fintype.card F ^ 2 := by
    intro D
    calc
      (∑ E : Dir, if D ≠ E then Fintype.card F ^ 2 else 0)
          = ∑ E ∈ (Finset.univ.erase D), Fintype.card F ^ 2 := by
            rw [← Finset.sum_filter]
            congr 1
            ext E
            simp [eq_comm]
      _ = (Fintype.card Dir - 1) * Fintype.card F ^ 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ D)]
            simp
  calc
    (∑ x : Dir × Dir, if x.1 ≠ x.2 then Fintype.card F ^ 2 else 0)
        = ∑ D : Dir, ∑ E : Dir, if D ≠ E then Fintype.card F ^ 2 else 0 := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ _D : Dir, (Fintype.card Dir - 1) * Fintype.card F ^ 2 := by
          apply Finset.sum_congr rfl
          intro D _hD
          rw [hinner]
    _ = Fintype.card Dir * (Fintype.card Dir - 1) * Fintype.card F ^ 2 := by
          simp [Finset.sum_const, Nat.mul_assoc]

/-- Cross-direction selected-pair count decomposed by direction fibers. -/
theorem direction_ne_mem_pair_card_eq_sum_directionFiber
    (Y : Finset (RS97PlaneSet F 3)) :
    ((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
        (fun pq => direction pq.1 ≠ direction pq.2 ∧ pq.1 ∈ Y ∧ pq.2 ∈ Y)).card =
      ∑ D : RS97PlaneDirection F 3,
        ∑ E ∈ (Finset.univ.erase D),
          (directionFiber Y D).card * (directionFiber Y E).card := by
  classical
  let Plane := RS97PlaneSet F 3
  let Dir := RS97PlaneDirection F 3
  let pairDir : Plane × Plane → Dir × Dir := fun pq => (direction pq.1, direction pq.2)
  have hfiber : ∀ ij : Dir × Dir,
      (((Finset.univ : Finset (Plane × Plane)).filter
          (fun pq => direction pq.1 ≠ direction pq.2 ∧ pq.1 ∈ Y ∧ pq.2 ∈ Y)).filter
          (fun pq => pairDir pq = ij)).card =
        if ij.1 ≠ ij.2 then
          (directionFiber Y ij.1).card * (directionFiber Y ij.2).card
        else 0 := by
    intro ij
    by_cases hne : ij.1 ≠ ij.2
    · have hset :
          ((Finset.univ : Finset (Plane × Plane)).filter
              (fun pq => direction pq.1 ≠ direction pq.2 ∧ pq.1 ∈ Y ∧ pq.2 ∈ Y)).filter
              (fun pq => pairDir pq = ij) =
            (directionFiber Y ij.1) ×ˢ (directionFiber Y ij.2) := by
        ext pq
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          mem_directionFiber, mem_directionFiber]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hpq
          exact ⟨⟨hpq.1.2.1, congrArg Prod.fst hpq.2⟩,
            ⟨hpq.1.2.2, congrArg Prod.snd hpq.2⟩⟩
        · intro hpq
          constructor
          · refine ⟨?_, hpq.1.1, hpq.2.1⟩
            intro hsame
            exact hne (by
              rw [← hpq.1.2, ← hpq.2.2]
              exact hsame)
          · exact Prod.ext hpq.1.2 hpq.2.2
      rw [ite_eq_left hne, hset, Finset.card_product]
    · have hset :
          ((Finset.univ : Finset (Plane × Plane)).filter
              (fun pq => direction pq.1 ≠ direction pq.2 ∧ pq.1 ∈ Y ∧ pq.2 ∈ Y)).filter
              (fun pq => pairDir pq = ij) = ∅ := by
        ext pq
        rw [Finset.mem_filter, Finset.mem_filter]
        simp
        intro hcross _hP _hQ hpair
        have heq : ij.1 = ij.2 := of_not_not hne
        have hfst : direction pq.1 = ij.1 := by
          simpa [pairDir] using congrArg Prod.fst hpair
        have hsnd : direction pq.2 = ij.2 := by
          simpa [pairDir] using congrArg Prod.snd hpair
        exact hcross (by
          rw [hfst, hsnd, heq])
      rw [ite_eq_right hne, hset]
      simp
  have hsum :
      ((Finset.univ : Finset (Plane × Plane)).filter
          (fun pq => direction pq.1 ≠ direction pq.2 ∧ pq.1 ∈ Y ∧ pq.2 ∈ Y)).card =
        ∑ ij : Dir × Dir,
          if ij.1 ≠ ij.2 then
            (directionFiber Y ij.1).card * (directionFiber Y ij.2).card
          else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Plane × Plane)).filter
        (fun pq => direction pq.1 ≠ direction pq.2 ∧ pq.1 ∈ Y ∧ pq.2 ∈ Y))
      (f := pairDir) (t := Finset.univ)
      (H := fun pq _hpq => Finset.mem_univ (pairDir pq))]
    apply Finset.sum_congr rfl
    intro ij _hij
    exact hfiber ij
  rw [hsum]
  calc
    (∑ ij : Dir × Dir,
        if ij.1 ≠ ij.2 then
          (directionFiber Y ij.1).card * (directionFiber Y ij.2).card
        else 0)
        = ∑ D : Dir, ∑ E : Dir,
            if D ≠ E then
              (directionFiber Y D).card * (directionFiber Y E).card
            else 0 := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ D : Dir,
          ∑ E ∈ (Finset.univ.erase D),
            (directionFiber Y D).card * (directionFiber Y E).card := by
          apply Finset.sum_congr rfl
          intro D _hD
          calc
            (∑ E : Dir,
                if D ≠ E then
                  (directionFiber Y D).card * (directionFiber Y E).card
                else 0)
                = ∑ E ∈ (Finset.univ.erase D),
                    (directionFiber Y D).card * (directionFiber Y E).card := by
                  rw [← Finset.sum_filter]
                  congr 1
                  ext E
                  simp [eq_comm]

/--
The exact dimension-three Grassmann sampler collision bound for a fixed
geometric plane family.  Under the sampler conditioned on two planes having
different directions, the probability that both sampled planes lie in `Y` is at
most the square of the uniform density of `Y`.
-/
theorem direction_ne_mem_pair_conditionalEventProb_le_sq_density_dim3
    (Y : Finset (RS97PlaneSet F 3)) :
    conditionalEventProb
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          direction pq.1 ≠ direction pq.2)
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          pq.1 ∈ Y ∧ pq.2 ∈ Y) ≤
      ((Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) ^ (2 : ℕ) := by
  classical
  let Dir := RS97PlaneDirection F 3
  let M : ℕ := Fintype.card Dir
  let q : ℕ := Fintype.card F
  let N : ℕ := Fintype.card (RS97PlaneSet F 3)
  let crossNat : ℕ :=
    ∑ D : Dir, ∑ E ∈ (Finset.univ.erase D),
      (directionFiber Y D).card * (directionFiber Y E).card
  let crossReal : ℝ :=
    ∑ D : Dir, ∑ E ∈ (Finset.univ.erase D),
      ((directionFiber Y D).card : ℝ) * ((directionFiber Y E).card : ℝ)
  have hnum_card :
      ((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun pq => direction pq.1 ≠ direction pq.2 ∧
            (pq.1 ∈ Y ∧ pq.2 ∈ Y))).card = crossNat := by
    simpa [crossNat, and_assoc] using
      direction_ne_mem_pair_card_eq_sum_directionFiber (F := F) Y
  have hnum_card_unfolded :
      ((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun x =>
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              direction pq.1 ≠ direction pq.2) x ∧
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              pq.1 ∈ Y ∧ pq.2 ∈ Y) x)).card = crossNat := by
    rw [show
      (Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun x =>
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              direction pq.1 ≠ direction pq.2) x ∧
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              pq.1 ∈ Y ∧ pq.2 ∈ Y) x) =
        (Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun pq => direction pq.1 ≠ direction pq.2 ∧
            (pq.1 ∈ Y ∧ pq.2 ∈ Y)) by
      ext pq
      simp]
    exact hnum_card
  have hden_card :
      ((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun pq => direction pq.1 ≠ direction pq.2)).card =
        M * (M - 1) * q ^ 2 := by
    simpa [M, q, Dir] using direction_ne_plane_pair_card_dim3 (F := F)
  have hnum_real :
      (((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun x =>
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              direction pq.1 ≠ direction pq.2) x ∧
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              pq.1 ∈ Y ∧ pq.2 ∈ Y) x)).card : ℝ) = (crossNat : ℝ) := by
    exact_mod_cast hnum_card_unfolded
  have hden_real :
      (((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun pq => direction pq.1 ≠ direction pq.2)).card : ℝ) =
        (M * (M - 1) * q ^ 2 : ℕ) := by
    exact_mod_cast hden_card
  have hcross_cast : (crossNat : ℝ) = crossReal := by
    simp [crossNat, crossReal, Nat.cast_sum, Nat.cast_mul]
  have hsumY :
      (∑ D : Dir, ((directionFiber Y D).card : ℝ)) = (Y.card : ℝ) := by
    exact_mod_cast sum_directionFiber_card_eq (F := F) Y
  have hcross_le :
      crossReal ≤ (((M : ℝ) - 1) / (M : ℝ)) * (Y.card : ℝ) ^ (2 : ℕ) := by
    have h :=
      sum_mul_sum_erase_le_card_sub_one_div_card_mul_sq_sum
        (a := fun D : Dir => ((directionFiber Y D).card : ℝ))
    simpa [crossReal, M, hsumY] using h
  have hnum_le :
      (crossNat : ℝ) ≤ (((M : ℝ) - 1) / (M : ℝ)) * (Y.card : ℝ) ^ (2 : ℕ) := by
    rw [hcross_cast]
    exact hcross_le
  have hq_pos_nat : 0 < q := by
    exact Fintype.card_pos_iff.mpr inferInstance
  have hq_two_nat : 2 ≤ q := Fintype.one_lt_card
  have hM_ge_q : q ≤ M := by
    simpa [M, q, Dir] using RS97PlaneDirection.card_le_card_dim3 (F := F)
  have hM_gt_one_nat : 1 < M := lt_of_lt_of_le (by omega) hM_ge_q
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hMsub_pos : (0 : ℝ) < (M - 1 : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hM_gt_one_nat
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hden_pos : (0 : ℝ) < (M * (M - 1) * q ^ 2 : ℕ) := by
    exact_mod_cast
      (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (by omega))
        (Nat.sub_pos_of_lt hM_gt_one_nat)) (pow_pos hq_pos_nat 2))
  have hN_eq : N = M * q := by
    simpa [N, M, q, Dir] using card_eq_direction_card_mul_cardF_dim3 (F := F)
  have hMsub_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    have hsub := Nat.sub_add_cancel (le_of_lt hM_gt_one_nat)
    have hsubR : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
      exact_mod_cast hsub
    linarith
  have hfrac :
      (((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun x =>
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              direction pq.1 ≠ direction pq.2) x ∧
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              pq.1 ∈ Y ∧ pq.2 ∈ Y) x)).card : ℝ) /
        (((Finset.univ : Finset (RS97PlaneSet F 3 × RS97PlaneSet F 3)).filter
          (fun pq => direction pq.1 ≠ direction pq.2)).card : ℝ) =
        (crossNat : ℝ) / (M * (M - 1) * q ^ 2 : ℕ) :=
    congrArg₂ (fun x y : ℝ => x / y) hnum_real hden_real
  calc
    conditionalEventProb
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          direction pq.1 ≠ direction pq.2)
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          pq.1 ∈ Y ∧ pq.2 ∈ Y)
        = (crossNat : ℝ) / (M * (M - 1) * q ^ 2 : ℕ) := by
          unfold conditionalEventProb
          simpa using hfrac
    _
        ≤ ((((M : ℝ) - 1) / (M : ℝ)) * (Y.card : ℝ) ^ (2 : ℕ)) /
            (M * (M - 1) * q ^ 2 : ℕ) := by
          exact div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
    _ = ((Y.card : ℝ) / (N : ℝ)) ^ (2 : ℕ) := by
          rw [hN_eq]
          field_simp [ne_of_gt hM_pos, ne_of_gt hMsub_pos, ne_of_gt hq_pos]
          push_cast
          rw [hMsub_cast]
          ring_nf

theorem direction_threshold_card_lt_of_density_twoR
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      ((2 * r + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) <
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    (2 * r + 1) * Fintype.card (RS97PlaneDirection F 3) < Y.card := by
  classical
  let q := Fintype.card F
  let n := Fintype.card (RS97PlaneDirection F 3)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card F)
  have hn_pos_nat : 0 < n := Fintype.card_pos_iff.mpr inferInstance
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hdense' :
      ((2 * r + 1 : ℕ) : ℝ) / (q : ℝ) <
        (Y.card : ℝ) / ((n : ℝ) * (q : ℝ)) := by
    simpa [q, n, card_eq_direction_card_mul_cardF_dim3 (F := F), Nat.cast_mul] using
      hdense
  have hreal :
      (((2 * r + 1 : ℕ) : ℝ) * (n : ℝ)) < (Y.card : ℝ) := by
    field_simp [hq_ne, hn_ne] at hdense'
    nlinarith [hq_pos, hn_pos]
  exact_mod_cast hreal

theorem exists_two_rich_direction_fibers_of_threshold
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hcount :
      (2 * r + 1) * Fintype.card (RS97PlaneDirection F 3) < Y.card) :
    ∃ Dx Dy : RS97PlaneDirection F 3,
      Dx ≠ Dy ∧
        r + 1 ≤ (directionFiber Y Dx).card ∧
        2 * r + 1 ≤ (directionFiber Y Dy).card := by
  classical
  let Dir := RS97PlaneDirection F 3
  let n := Fintype.card Dir
  let q := Fintype.card F
  let f : Dir → ℕ := fun D => (directionFiber Y D).card
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr inferInstance
  have hq_le_n : q ≤ n := RS97PlaneDirection.card_le_card_dim3 (F := F)
  have hsum : (∑ D : Dir, f D) = Y.card := by
    simpa [Dir, f] using sum_directionFiber_card_eq (F := F) Y
  have hfiber_le : ∀ D : Dir, f D ≤ q := by
    intro D
    simpa [Dir, q, f] using directionFiber_card_le_cardF_dim3 (F := F) Y D
  have hbig : ∃ Dy : Dir, 2 * r + 1 ≤ f Dy := by
    by_contra hnone
    have hall : ∀ D : Dir, f D ≤ 2 * r := by
      intro D
      have hnot : ¬ 2 * r + 1 ≤ f D := by
        intro hD
        exact hnone ⟨D, hD⟩
      omega
    have hY_le : Y.card ≤ n * (2 * r) := by
      rw [← hsum]
      calc
        (∑ D : Dir, f D) ≤ ∑ _D : Dir, 2 * r := by
          apply Finset.sum_le_sum
          intro D _hD
          exact hall D
        _ = n * (2 * r) := by
          simp [n, Finset.sum_const]
    have hlt_mul : n * (2 * r) < (2 * r + 1) * n := by
      calc
        n * (2 * r) < n * (2 * r + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (2 * r)) hn_pos
        _ = (2 * r + 1) * n := Nat.mul_comm _ _
    have hltY : n * (2 * r) < Y.card := by
      exact hlt_mul.trans (by simpa [n] using hcount)
    exact (not_lt_of_ge hY_le hltY)
  rcases hbig with ⟨Dy, hy⟩
  have hx : ∃ Dx : Dir, Dx ≠ Dy ∧ r + 1 ≤ f Dx := by
    by_contra hnone
    have hall_other : ∀ D : Dir, D ≠ Dy → f D ≤ r := by
      intro D hD
      have hnot : ¬ r + 1 ≤ f D := by
        intro hrich
        exact hnone ⟨D, hD, hrich⟩
      omega
    have hsplit :
        (∑ D : Dir, f D) =
          f Dy + ∑ D ∈ (Finset.univ : Finset Dir).erase Dy, f D := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset Dir) f (Finset.mem_univ Dy)]
    have hother_le :
        (∑ D ∈ (Finset.univ : Finset Dir).erase Dy, f D) ≤
          ((Finset.univ : Finset Dir).erase Dy).card * r := by
      calc
        (∑ D ∈ (Finset.univ : Finset Dir).erase Dy, f D) ≤
            ∑ _D ∈ (Finset.univ : Finset Dir).erase Dy, r := by
              apply Finset.sum_le_sum
              intro D hD
              exact hall_other D (Finset.mem_erase.mp hD).1
        _ = ((Finset.univ : Finset Dir).erase Dy).card * r := by
              simp [Finset.sum_const]
    have herase_card :
        ((Finset.univ : Finset Dir).erase Dy).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ Dy)]
      simp [n]
    have hY_le : Y.card ≤ q + (n - 1) * r := by
      rw [← hsum, hsplit]
      exact Nat.add_le_add (hfiber_le Dy) (by simpa [herase_card] using hother_le)
    have hbound : q + (n - 1) * r ≤ (2 * r + 1) * n := by
      have hpart : q + (n - 1) * r ≤ n + n * r := by
        exact Nat.add_le_add hq_le_n
          (Nat.mul_le_mul_right r (Nat.sub_le n 1))
      have hpart2 : n + n * r ≤ (2 * r + 1) * n := by
        calc
          n + n * r = (r + 1) * n := by ring
          _ ≤ (2 * r + 1) * n := by
            exact Nat.mul_le_mul_right n (by omega)
      exact hpart.trans hpart2
    have hthreshold_le : Y.card ≤ (2 * r + 1) * n := hY_le.trans hbound
    exact (not_lt_of_ge hthreshold_le (by simpa [n] using hcount))
  rcases hx with ⟨Dx, hDx_ne, hxrich⟩
  exact ⟨Dx, Dy, hDx_ne, hxrich, hy⟩

/--
Select a stack of a prescribed size from a rich direction fiber.
This is the finite-selection part of the `S₂` rich-stack step.
-/
theorem exists_substack_card_eq_of_le_directionFiber_card {d n : ℕ}
    {Y : Finset (RS97PlaneSet F d)} {D : RS97PlaneDirection F d}
    (hcard : n ≤ (directionFiber Y D).card) :
    ∃ X : Finset (RS97PlaneSet F d),
      X ⊆ Y ∧ X.card = n ∧ ∀ P ∈ X, direction P = D := by
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨X, ?_, hXcard, ?_⟩
  · intro P hP
    exact directionFiber_subset Y D (hXsub hP)
  · intro P hP
    exact direction_eq_of_mem_directionFiber (hXsub hP)

/--
Two selected rich stacks from two genuine paper-plane direction fibers.  The
left stack has size `nx` and the right stack has size `ny`; a normalizing change of
coordinates (`RichDirectionStacks.normalize`) turns these into the `x = const` and
`y = const` stacks used by Lemma 4.
-/
structure RichDirectionStacks {d : ℕ} (Y : Finset (RS97PlaneSet F d))
    (nx ny : ℕ) where
  Dx : RS97PlaneDirection F d
  Dy : RS97PlaneDirection F d
  directions_ne : Dx ≠ Dy
  Xstack : Finset (RS97PlaneSet F d)
  Ystack : Finset (RS97PlaneSet F d)
  X_subset : Xstack ⊆ Y
  Y_subset : Ystack ⊆ Y
  X_card : Xstack.card = nx
  Y_card : Ystack.card = ny
  X_direction : ∀ P ∈ Xstack, direction P = Dx
  Y_direction : ∀ P ∈ Ystack, direction P = Dy

/--
Once two rich direction fibers are found by averaging, choose the plane
subfamilies used by the interpolation proof.
-/
theorem exists_richDirectionStacks_of_le_directionFiber_card {d nx ny : ℕ}
    {Y : Finset (RS97PlaneSet F d)} {Dx Dy : RS97PlaneDirection F d}
    (hxy : Dx ≠ Dy)
    (hx : nx ≤ (directionFiber Y Dx).card)
    (hy : ny ≤ (directionFiber Y Dy).card) :
    Nonempty (RichDirectionStacks Y nx ny) := by
  obtain ⟨Xstack, hXsub, hXcard, hXdir⟩ :=
    exists_substack_card_eq_of_le_directionFiber_card (Y := Y) (D := Dx) hx
  obtain ⟨Ystack, hYsub, hYcard, hYdir⟩ :=
    exists_substack_card_eq_of_le_directionFiber_card (Y := Y) (D := Dy) hy
  exact ⟨{
    Dx := Dx
    Dy := Dy
    directions_ne := hxy
    Xstack := Xstack
    Ystack := Ystack
    X_subset := hXsub
    Y_subset := hYsub
    X_card := hXcard
    Y_card := hYcard
    X_direction := hXdir
    Y_direction := hYdir }⟩

/--
The genuine `S₂` rich-stack selection step for RS97 Lemma 4: a family of paper
planes with density above `(2r+1)/|F|` contains two distinct direction stacks,
one of size `r+1` and one of size `2r+1`.

The proof applies the direction-fiber threshold count, then converts the
two rich fibers into direction stacks with the required cardinalities.
-/
theorem exists_two_richDirectionStacks_of_density_twoR
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      ((2 * r + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) <
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    Nonempty (RichDirectionStacks Y (r + 1) (2 * r + 1)) := by
  rcases exists_two_rich_direction_fibers_of_threshold (F := F) Y r
      (direction_threshold_card_lt_of_density_twoR (F := F) Y r hdense) with
    ⟨Dx, Dy, hne, hx, hy⟩
  exact exists_richDirectionStacks_of_le_directionFiber_card (Y := Y)
    (Dx := Dx) (Dy := Dy) hne hx hy

/--
A linear coordinate change puts two transverse paper-plane directions into the
normalized Lemma 4 coordinates: `Dx` becomes the `x = const` stack direction and
`Dy` becomes the `y = const` stack direction.
-/
structure NormalizesDirections
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (Dx Dy : RS97PlaneDirection F 3) : Prop where
  map_x :
    Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
      (Dx : Submodule F (Fin 3 → F)) =
        (xStackDirection (F := F) : Submodule F (Fin 3 → F))
  map_y :
    Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
      (Dy : Submodule F (Fin 3 → F)) =
        (yStackDirection (F := F) : Submodule F (Fin 3 → F))

/--
Finite-family image under an invertible linear change of ambient coordinates.
-/
noncomputable def mapLinearEquivFinset {d : ℕ}
    (X : Finset (RS97PlaneSet F d))
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    Finset (RS97PlaneSet F d) :=
  X.map (mapLinearEquivEquiv (F := F) φ).toEmbedding

@[simp]
theorem mem_mapLinearEquivFinset {d : ℕ}
    {X : Finset (RS97PlaneSet F d)}
    {φ : (Fin d → F) ≃ₗ[F] (Fin d → F)} {Q : RS97PlaneSet F d} :
    Q ∈ mapLinearEquivFinset X φ ↔
      ∃ P ∈ X, mapLinearEquiv P φ = Q := by
  constructor
  · intro hQ
    refine ⟨(mapLinearEquivEquiv (F := F) φ).symm Q, ?_, ?_⟩
    · simpa [mapLinearEquivFinset] using hQ
    · exact (mapLinearEquivEquiv (F := F) φ).apply_symm_apply Q
  · rintro ⟨P, hP, rfl⟩
    have hsymm :
        (mapLinearEquivEquiv (F := F) φ).symm (mapLinearEquiv P φ) = P :=
      (mapLinearEquivEquiv (F := F) φ).left_inv P
    simpa [mapLinearEquivFinset, hsymm] using hP

@[simp]
theorem card_mapLinearEquivFinset {d : ℕ}
    (X : Finset (RS97PlaneSet F d))
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    (mapLinearEquivFinset X φ).card = X.card := by
  simp [mapLinearEquivFinset]

theorem mapLinearEquivFinset_subset {d : ℕ}
    {X Y : Finset (RS97PlaneSet F d)}
    {φ : (Fin d → F) ≃ₗ[F] (Fin d → F)}
    (hXY : X ⊆ Y) :
    mapLinearEquivFinset X φ ⊆ mapLinearEquivFinset Y φ := by
  intro Q hQ
  rcases mem_mapLinearEquivFinset.mp hQ with ⟨P, hP, rfl⟩
  exact mem_mapLinearEquivFinset.mpr ⟨P, hXY hP, rfl⟩

theorem direction_mapLinearEquiv_eq_xStackDirection_of_normalizes
    {Dx Dy : RS97PlaneDirection F 3} {P : RS97PlaneSet F 3}
    {φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)}
    (hφ : NormalizesDirections φ Dx Dy) (hP : direction P = Dx) :
    direction (mapLinearEquiv P φ) = xStackDirection (F := F) := by
  apply Subtype.ext
  calc
    ((direction (mapLinearEquiv P φ) : RS97PlaneDirection F 3) :
        Submodule F (Fin 3 → F))
        = Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
            (direction P : Submodule F (Fin 3 → F)) :=
          direction_mapLinearEquiv P φ
    _ = Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
          (Dx : Submodule F (Fin 3 → F)) := by rw [hP]
    _ = (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := hφ.map_x

theorem direction_mapLinearEquiv_eq_yStackDirection_of_normalizes
    {Dx Dy : RS97PlaneDirection F 3} {P : RS97PlaneSet F 3}
    {φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)}
    (hφ : NormalizesDirections φ Dx Dy) (hP : direction P = Dy) :
    direction (mapLinearEquiv P φ) = yStackDirection (F := F) := by
  apply Subtype.ext
  calc
    ((direction (mapLinearEquiv P φ) : RS97PlaneDirection F 3) :
        Submodule F (Fin 3 → F))
        = Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
            (direction P : Submodule F (Fin 3 → F)) :=
          direction_mapLinearEquiv P φ
    _ = Submodule.map (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
          (Dy : Submodule F (Fin 3 → F)) := by rw [hP]
    _ = (yStackDirection (F := F) : Submodule F (Fin 3 → F)) := hφ.map_y

/--
Transport two selected rich direction stacks through a normalizing coordinate
change.  The resulting stacks are genuine coordinate stacks.
-/
noncomputable def RichDirectionStacks.normalize
    {Y : Finset (RS97PlaneSet F 3)} {nx ny : ℕ}
    (S : RichDirectionStacks Y nx ny)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (hφ : NormalizesDirections φ S.Dx S.Dy) :
    RichDirectionStacks (mapLinearEquivFinset Y φ) nx ny where
  Dx := xStackDirection (F := F)
  Dy := yStackDirection (F := F)
  directions_ne := xStackDirection_ne_yStackDirection
  Xstack := mapLinearEquivFinset S.Xstack φ
  Ystack := mapLinearEquivFinset S.Ystack φ
  X_subset := mapLinearEquivFinset_subset S.X_subset
  Y_subset := mapLinearEquivFinset_subset S.Y_subset
  X_card := by simp [S.X_card]
  Y_card := by simp [S.Y_card]
  X_direction := by
    intro Q hQ
    rcases mem_mapLinearEquivFinset.mp hQ with ⟨P, hP, rfl⟩
    exact direction_mapLinearEquiv_eq_xStackDirection_of_normalizes hφ
      (S.X_direction P hP)
  Y_direction := by
    intro Q hQ
    rcases mem_mapLinearEquivFinset.mp hQ with ⟨P, hP, rfl⟩
    exact direction_mapLinearEquiv_eq_yStackDirection_of_normalizes hφ
      (S.Y_direction P hP)

theorem exists_eq_xStackPlaneSet_of_mem_directionFiber_xStackDirection
    {Y : Finset (RS97PlaneSet F 3)} {P : RS97PlaneSet F 3}
    (hP : P ∈ directionFiber Y (xStackDirection (F := F))) :
    ∃ a : F, P = xStackPlaneSet (F := F) a :=
  exists_eq_xStackPlaneSet_of_direction_eq_xStackDirection
    (direction_eq_of_mem_directionFiber hP)

theorem exists_eq_yStackPlaneSet_of_mem_directionFiber_yStackDirection
    {Y : Finset (RS97PlaneSet F 3)} {P : RS97PlaneSet F 3}
    (hP : P ∈ directionFiber Y (yStackDirection (F := F))) :
    ∃ b : F, P = yStackPlaneSet (F := F) b :=
  exists_eq_yStackPlaneSet_of_direction_eq_yStackDirection
    (direction_eq_of_mem_directionFiber hP)

omit [Fintype F] [DecidableEq F] in
/-- Distinct two-dimensional directions in `F³` meet in exactly one dimension. -/
theorem finrank_inf_eq_one_of_distinct_two_dim
    {s t : Submodule F (Fin 3 → F)}
    (hs : Module.finrank F s = 2) (ht : Module.finrank F t = 2)
    (hne : s ≠ t) :
    Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) = 1 := by
  have hpos := finrank_inf_pos_of_distinct_two_dim (F := F) hs ht hne
  have hle : Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) ≤ 2 := by
    have hmono : Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) ≤
        Module.finrank F s :=
      Submodule.finrank_mono inf_le_left
    rwa [hs] at hmono
  have hne_two : Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) ≠ 2 := by
    intro hinf
    apply hne
    have his : (s ⊓ t : Submodule F (Fin 3 → F)) = s :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hinf, hs])
    have hit : (s ⊓ t : Submodule F (Fin 3 → F)) = t :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hinf, ht])
    exact his.symm.trans hit
  omega

omit [Fintype F] [DecidableEq F] in
/-- Distinct two-dimensional directions in `F³` span the whole ambient space. -/
theorem sup_eq_top_of_distinct_two_dim
    {s t : Submodule F (Fin 3 → F)}
    (hs : Module.finrank F s = 2) (ht : Module.finrank F t = 2)
    (hne : s ≠ t) :
    s ⊔ t = (⊤ : Submodule F (Fin 3 → F)) := by
  have hV : Module.finrank F (Fin 3 → F) = 3 := by
    rw [Module.finrank_fin_fun]
  have hsup_le : Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) ≤ 3 := by
    have htop := Submodule.finrank_le (s ⊔ t : Submodule F (Fin 3 → F))
    rwa [hV] at htop
  have hsup_ge : 2 ≤ Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) := by
    have hle : Module.finrank F s ≤
        Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.finrank_mono le_sup_left
    rwa [hs] at hle
  have hsup_ne_two :
      Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) ≠ 2 := by
    intro hsup
    apply hne
    have hssup : s = (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hs, hsup])
    have htsup : t = (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [ht, hsup])
    exact hssup.trans htsup.symm
  have hsup_fin : Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) = 3 := by
    omega
  apply Submodule.eq_top_of_finrank_eq
  rw [hsup_fin, hV]

omit [Fintype F] [DecidableEq F] in
theorem coord1_mem_xStackDirection :
    (Pi.single (1 : Fin 3) (1 : F)) ∈
      (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
  change (Pi.single (1 : Fin 3) (1 : F)) ∈
    (PCP.RazSafra.xStackPlane (F := F) 0).dirSpan
  rw [PCP.RazSafra.xStackPlane, AffPlane.dirSpan]
  have h : Pi.single (1 : Fin 3) (1 : F) = ![0, 1, 0] := by
    ext i
    fin_cases i <;> simp [Pi.single]
  exact Submodule.subset_span (by simp [h])

omit [Fintype F] [DecidableEq F] in
theorem coord2_mem_xStackDirection :
    (Pi.single (2 : Fin 3) (1 : F)) ∈
      (xStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
  change (Pi.single (2 : Fin 3) (1 : F)) ∈
    (PCP.RazSafra.xStackPlane (F := F) 0).dirSpan
  rw [PCP.RazSafra.xStackPlane, AffPlane.dirSpan]
  have h : Pi.single (2 : Fin 3) (1 : F) = ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [Pi.single]
  exact Submodule.subset_span (by simp [h])

omit [Fintype F] [DecidableEq F] in
theorem coord0_mem_yStackDirection :
    (Pi.single (0 : Fin 3) (1 : F)) ∈
      (yStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
  change (Pi.single (0 : Fin 3) (1 : F)) ∈
    (PCP.RazSafra.yStackPlane (F := F) 0).dirSpan
  rw [PCP.RazSafra.yStackPlane, AffPlane.dirSpan]
  have h : Pi.single (0 : Fin 3) (1 : F) = ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [Pi.single]
  exact Submodule.subset_span (by simp [h])

omit [Fintype F] [DecidableEq F] in
theorem coord2_mem_yStackDirection :
    (Pi.single (2 : Fin 3) (1 : F)) ∈
      (yStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
  change (Pi.single (2 : Fin 3) (1 : F)) ∈
    (PCP.RazSafra.yStackPlane (F := F) 0).dirSpan
  rw [PCP.RazSafra.yStackPlane, AffPlane.dirSpan]
  have h : Pi.single (2 : Fin 3) (1 : F) = ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [Pi.single]
  exact Submodule.subset_span (by simp [h])

omit [Fintype F] [DecidableEq F] in
/--
Simultaneous direction normal form for the `S₂` rich-stack argument: two distinct
two-dimensional directions in `F³` are carried by one linear change of coordinates to the
`x = const` and `y = const` stack directions. This turns the two rich direction fibers found
by averaging into the literal coordinate stacks used by the normalized interpolation
construction.
-/
theorem exists_normalizesDirections_of_ne
    {Dx Dy : RS97PlaneDirection F 3} (hxy : Dx ≠ Dy) :
    ∃ φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F), NormalizesDirections φ Dx Dy := by
  classical
  let V := Fin 3 → F
  let s : Submodule F V := (Dx : Submodule F V)
  let t : Submodule F V := (Dy : Submodule F V)
  have hs : Module.finrank F s = 2 := Dx.property
  have ht : Module.finrank F t = 2 := Dy.property
  have hne : s ≠ t := by
    intro hst
    exact hxy (Subtype.ext hst)
  have hinf : Module.finrank F (s ⊓ t : Submodule F V) = 1 :=
    finrank_inf_eq_one_of_distinct_two_dim (F := F) hs ht hne
  obtain ⟨u, hu0, hus, hut⟩ := exists_shared_dir_of_distinct_two_dim hs ht hne
  have huinf : u ∈ (s ⊓ t : Submodule F V) := ⟨hus, hut⟩
  have hspan_u_le : F ∙ u ≤ (s ⊓ t : Submodule F V) := by
    rw [Submodule.span_le]
    intro z hz
    simp at hz
    rw [hz]
    exact huinf
  have hspan_u_eq : F ∙ u = (s ⊓ t : Submodule F V) := by
    refine Submodule.eq_of_le_of_finrank_eq hspan_u_le ?_
    rw [finrank_span_singleton hu0, hinf]
  have hs_not_le_inf : ¬ (s : Set V) ⊆ (s ⊓ t : Submodule F V) := by
    intro hleSet
    have hle : s ≤ (s ⊓ t : Submodule F V) := hleSet
    have hfr := Submodule.finrank_mono hle
    rw [hs, hinf] at hfr
    omega
  obtain ⟨v, hvs, hvnotinf⟩ := Set.not_subset.mp hs_not_le_inf
  have ht_not_le_inf : ¬ (t : Set V) ⊆ (s ⊓ t : Submodule F V) := by
    intro hleSet
    have hle : t ≤ (s ⊓ t : Submodule F V) := hleSet
    have hfr := Submodule.finrank_mono hle
    rw [ht, hinf] at hfr
    omega
  obtain ⟨w, hwt, hwnotinf⟩ := Set.not_subset.mp ht_not_le_inf
  have hv_not_t : v ∉ t := by
    intro hvt
    exact hvnotinf ⟨hvs, hvt⟩
  have hv_not_span_u :
      v ∉ Submodule.span F (Set.range (fun _ : Fin 1 => u)) := by
    intro hvspan
    apply hvnotinf
    rw [← hspan_u_eq]
    simpa using hvspan
  have hw_not_span_u :
      w ∉ Submodule.span F (Set.range (fun _ : Fin 1 => u)) := by
    intro hwspan
    apply hwnotinf
    rw [← hspan_u_eq]
    simpa using hwspan
  let xpair : Fin 2 → V := Fin.cons v (fun _ : Fin 1 => u)
  have hli_xpair : LinearIndependent F xpair := by
    dsimp [xpair]
    apply LinearIndependent.finCons
    · rw [linearIndependent_unique_iff]
      exact hu0
    · exact hv_not_span_u
  have hxpair_le_s : Submodule.span F (Set.range xpair) ≤ s := by
    rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    fin_cases i
    · simpa [xpair] using hvs
    · simpa [xpair] using hus
  have hxpair_fin : Module.finrank F (Submodule.span F (Set.range xpair)) = 2 := by
    rw [finrank_span_eq_card hli_xpair]
    simp
  have hxpair_eq_s : Submodule.span F (Set.range xpair) = s :=
    Submodule.eq_of_le_of_finrank_eq hxpair_le_s (by rw [hxpair_fin, hs])
  let tail : Fin 2 → V := Fin.cons w (fun _ : Fin 1 => u)
  have hli_tail : LinearIndependent F tail := by
    dsimp [tail]
    apply LinearIndependent.finCons
    · rw [linearIndependent_unique_iff]
      exact hu0
    · exact hw_not_span_u
  have htail_le_t : Submodule.span F (Set.range tail) ≤ t := by
    rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    fin_cases i
    · simpa [tail] using hwt
    · simpa [tail] using hut
  have htail_fin : Module.finrank F (Submodule.span F (Set.range tail)) = 2 := by
    rw [finrank_span_eq_card hli_tail]
    simp
  have htail_eq_t : Submodule.span F (Set.range tail) = t :=
    Submodule.eq_of_le_of_finrank_eq htail_le_t (by rw [htail_fin, ht])
  let source : Fin 3 → V := Fin.cons v tail
  have hv_not_tail : v ∉ Submodule.span F (Set.range tail) := by
    intro hvtail
    apply hv_not_t
    rwa [htail_eq_t] at hvtail
  have hli_source : LinearIndependent F source := by
    dsimp [source]
    exact LinearIndependent.finCons hli_tail hv_not_tail
  have hsource_span_top : Submodule.span F (Set.range source) = (⊤ : Submodule F V) := by
    exact LinearIndependent.span_eq_top_of_card_eq_finrank hli_source (by
      rw [Fintype.card_fin, Module.finrank_fin_fun])
  let bsrc : Module.Basis (Fin 3) F V :=
    Module.Basis.mk hli_source (by rw [hsource_span_top])
  let btgt : Module.Basis (Fin 3) F V :=
    (Pi.basisFun F (Fin 3)).reindex (Equiv.swap (0 : Fin 3) 1)
  let φ : V ≃ₗ[F] V := bsrc.equiv btgt (Equiv.refl (Fin 3))
  have hbsrc0 : bsrc 0 = v := by
    calc
      bsrc 0 = source 0 := by simp [bsrc]
      _ = v := rfl
  have hbsrc1 : bsrc 1 = w := by
    calc
      bsrc 1 = source 1 := by simp [bsrc]
      _ = w := rfl
  have hbsrc2 : bsrc 2 = u := by
    calc
      bsrc 2 = source 2 := by simp [bsrc]
      _ = u := rfl
  have hbtgt0 : btgt 0 = Pi.single (1 : Fin 3) (1 : F) := by
    simp [btgt, Pi.basisFun_apply]
  have hbtgt1 : btgt 1 = Pi.single (0 : Fin 3) (1 : F) := by
    simp [btgt, Pi.basisFun_apply]
  have hbtgt2 : btgt 2 = Pi.single (2 : Fin 3) (1 : F) := by
    rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
    have hswap : (Equiv.swap (0 : Fin 3) 1).symm 2 = (2 : Fin 3) := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [hswap]
  have hφv : φ v = btgt 0 := by
    rw [← hbsrc0]
    exact Module.Basis.equiv_apply bsrc 0 btgt (Equiv.refl (Fin 3))
  have hφw : φ w = btgt 1 := by
    rw [← hbsrc1]
    exact Module.Basis.equiv_apply bsrc 1 btgt (Equiv.refl (Fin 3))
  have hφu : φ u = btgt 2 := by
    rw [← hbsrc2]
    exact Module.Basis.equiv_apply bsrc 2 btgt (Equiv.refl (Fin 3))
  have hmap_s :
      Submodule.map (φ : V →ₗ[F] V) s =
        (xStackDirection (F := F) : Submodule F V) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← hxpair_eq_s, Submodule.map_span, Submodule.span_le]
      rintro z ⟨y, hy, rfl⟩
      rcases hy with ⟨i, rfl⟩
      fin_cases i
      · simpa [xpair, hφv, hbtgt0] using coord1_mem_xStackDirection (F := F)
      · simpa [xpair, hφu, hbtgt2] using coord2_mem_xStackDirection (F := F)
    · rw [LinearEquiv.finrank_map_eq, hs, (xStackDirection (F := F)).property]
  have hmap_t :
      Submodule.map (φ : V →ₗ[F] V) t =
        (yStackDirection (F := F) : Submodule F V) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← htail_eq_t, Submodule.map_span, Submodule.span_le]
      rintro z ⟨y, hy, rfl⟩
      rcases hy with ⟨i, rfl⟩
      fin_cases i
      · simpa [tail, hφw, hbtgt1] using coord0_mem_yStackDirection (F := F)
      · simpa [tail, hφu, hbtgt2] using coord2_mem_yStackDirection (F := F)
    · rw [LinearEquiv.finrank_map_eq, ht, (yStackDirection (F := F)).property]
  exact ⟨φ, hmap_s, hmap_t⟩

/--
Combined `S₂` selection and normalization: after a linear change of coordinates,
the two rich stacks guaranteed by the paper's density threshold are literal
`x = const` and `y = const` coordinate stacks.
-/
theorem exists_normalized_richDirectionStacks_of_density_twoR
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      ((2 * r + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) <
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    ∃ φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F),
      ∃ S : RichDirectionStacks (mapLinearEquivFinset Y φ) (r + 1) (2 * r + 1),
        S.Dx = xStackDirection (F := F) ∧
          S.Dy = yStackDirection (F := F) := by
  rcases exists_two_richDirectionStacks_of_density_twoR Y r hdense with ⟨S⟩
  rcases exists_normalizesDirections_of_ne S.directions_ne with ⟨φ, hφ⟩
  exact ⟨φ, S.normalize φ hφ, rfl, rfl⟩

theorem RichDirectionStacks.xStackCoordSet_card
    {Y : Finset (RS97PlaneSet F 3)} {nx ny : ℕ}
    (S : RichDirectionStacks Y nx ny)
    (hDx : S.Dx = xStackDirection (F := F)) :
    (xStackCoordSet S.Xstack).card = nx := by
  rw [xStackCoordSet_card_eq_of_direction]
  · exact S.X_card
  · intro P hP
    rw [S.X_direction P hP, hDx]

theorem RichDirectionStacks.yStackCoordSet_card
    {Y : Finset (RS97PlaneSet F 3)} {nx ny : ℕ}
    (S : RichDirectionStacks Y nx ny)
    (hDy : S.Dy = yStackDirection (F := F)) :
    (yStackCoordSet S.Ystack).card = ny := by
  rw [yStackCoordSet_card_eq_of_direction]
  · exact S.Y_card
  · intro P hP
    rw [S.Y_direction P hP, hDy]

theorem RichDirectionStacks.xStackPlaneSet_mem_of_mem_coordSet
    {Y : Finset (RS97PlaneSet F 3)} {nx ny : ℕ}
    (S : RichDirectionStacks Y nx ny)
    (hDx : S.Dx = xStackDirection (F := F))
    {a : F} (ha : a ∈ xStackCoordSet S.Xstack) :
    xStackPlaneSet (F := F) a ∈ Y := by
  rcases mem_xStackCoordSet.mp ha with ⟨P, hP, hcoord⟩
  have hdir : direction P = xStackDirection (F := F) := by
    rw [S.X_direction P hP, hDx]
  have hPeq := eq_xStackPlaneSet_xStackCoord_of_direction_eq_xStackDirection hdir
  rw [hcoord] at hPeq
  rw [← hPeq]
  exact S.X_subset hP

theorem RichDirectionStacks.yStackPlaneSet_mem_of_mem_coordSet
    {Y : Finset (RS97PlaneSet F 3)} {nx ny : ℕ}
    (S : RichDirectionStacks Y nx ny)
    (hDy : S.Dy = yStackDirection (F := F))
    {b : F} (hb : b ∈ yStackCoordSet S.Ystack) :
    yStackPlaneSet (F := F) b ∈ Y := by
  rcases mem_yStackCoordSet.mp hb with ⟨P, hP, hcoord⟩
  have hdir : direction P = yStackDirection (F := F) := by
    rw [S.Y_direction P hP, hDy]
  have hPeq := eq_yStackPlaneSet_yStackCoord_of_direction_eq_yStackDirection hdir
  rw [hcoord] at hPeq
  rw [← hPeq]
  exact S.Y_subset hP

/--
In the geometric point-set plane type, two representatives with the same
direction span that intersect by a line are definitionally the same plane.
-/
theorem eq_of_chart_intersectByLine_of_dirSpan_eq {d : ℕ}
    {P Q : RS97PlaneSet F d}
    (hinter : (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d))
    (hspan : (P.chart : AffPlane F d).dirSpan = (Q.chart : AffPlane F d).dirSpan) :
    P = Q :=
  RS97PlaneSet.ext_of_chart_points_eq
    (AffPlane.points_eq_of_intersectByLine_of_dirSpan_eq hinter hspan)

/--
Line-intersection version of
`RS97PlaneSet.eq_of_chart_intersectByLine_of_dirSpan_eq`.
-/
theorem eq_of_chart_lineIntersection_of_dirSpan_eq {d : ℕ}
    {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ)
    (hspan : (P.chart : AffPlane F d).dirSpan = (Q.chart : AffPlane F d).dirSpan) :
    P = Q :=
  RS97PlaneSet.ext_of_chart_points_eq
    (AffPlane.points_eq_of_lineIntersection_of_dirSpan_eq hline hspan)

end RS97PlaneSet

/-- A chosen degree-`≤ r` global encoding restricting to the table entry `T P` on the
chart of `P` (it exists by `RS97PlaneSet.exists_restrictsTo`). -/
noncomputable def rs97PlaneSetLocalExtension
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (P : RS97PlaneSet F 3) : RS97Encoding F 3 r :=
  Classical.choose (RS97PlaneSet.exists_restrictsTo hTdeg P)

theorem rs97PlaneSetLocalExtension_restrictsTo
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (P : RS97PlaneSet F 3) :
    P.restrictsTo T (rs97PlaneSetLocalExtension T r hTdeg P) :=
  Classical.choose_spec (RS97PlaneSet.exists_restrictsTo hTdeg P)

/--
The same geometric plane table expressed in any chosen chart for that plane.
The ambient extension is only a recharting device; the final plane-set
statements still refer to the original table `T P` on `P.chart`.
-/
noncomputable def rs97PlaneSetRechartTable
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (P : RS97PlaneSet F 3) (p : AffPlane F 3) :
    MvPolynomial (Fin 2) F :=
  restrictToPlanePolynomial
    ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
      MvPolynomial (Fin 3) F) p

theorem rs97PlaneSetRechartTable_totalDegree_le
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (P : RS97PlaneSet F 3) (p : AffPlane F 3) :
    (rs97PlaneSetRechartTable T r hTdeg P p).totalDegree ≤ r := by
  exact (restrictToPlanePolynomial_totalDegree_le
    ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
      MvPolynomial (Fin 3) F) p).trans
        (rs97PlaneSetLocalExtension T r hTdeg P).property

omit [Fintype F] [DecidableEq F] in
/--
If both chart directions have zero ambient `y` coordinate, the chart direction
lies in the normalized `y = const` direction.
-/
theorem AffPlane.dirSpan_le_yStackDirection_of_coord1_eq_zero
    (p : AffPlane F 3) (h1 : p.dir1 1 = 0) (h2 : p.dir2 1 = 0) :
    p.dirSpan ≤ (RS97PlaneSet.yStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
  intro v hv
  rw [AffPlane.dirSpan, Submodule.mem_span_pair] at hv
  rcases hv with ⟨s, t, rfl⟩
  change (fun i : Fin 3 => s * p.dir1 i + t * p.dir2 i) ∈
    (yStackPlane (F := F) 0).dirSpan
  rw [yStackPlane, AffPlane.dirSpan, Submodule.mem_span_pair]
  refine ⟨s * p.dir1 0 + t * p.dir2 0, s * p.dir1 2 + t * p.dir2 2, ?_⟩
  ext i
  fin_cases i <;> simp [h1, h2]

omit [Fintype F] in
theorem AffPlane.dir1_coord1_ne_zero_or_dir2_coord1_ne_zero_of_indep_dirSpan_ne_yStack
    (p : AffPlane F 3) (hp : p.Indep)
    (hne : p.dirSpan ≠
      (RS97PlaneSet.yStackDirection (F := F) : Submodule F (Fin 3 → F))) :
    p.dir1 1 ≠ 0 ∨ p.dir2 1 ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hle := p.dirSpan_le_yStackDirection_of_coord1_eq_zero h.1 h.2
  have hpfin : Module.finrank F p.dirSpan = 2 :=
    p.dirSpan_finrank_eq_of_indep hp
  have hyfin :
      Module.finrank F
        ((RS97PlaneSet.yStackDirection (F := F) : RS97PlaneDirection F 3) :
          Submodule F (Fin 3 → F)) = 2 :=
    (RS97PlaneSet.yStackDirection (F := F)).property
  exact hne (Submodule.eq_of_le_of_finrank_eq hle (hpfin.trans hyfin.symm))

omit [Fintype F] [DecidableEq F] in
/-- A chart for the same plane whose first parameter is ambient coordinate `1`,
when the first original direction has nonzero coordinate `1`. -/
noncomputable def AffPlane.yCoordinateChartOfDir1 (p : AffPlane F 3) :
    AffPlane F 3 where
  base := p.pointAt ![-p.base 1 * (p.dir1 1)⁻¹, 0]
  dir1 := fun i => (p.dir1 1)⁻¹ * p.dir1 i
  dir2 := fun i => p.dir2 i - p.dir2 1 * (p.dir1 1)⁻¹ * p.dir1 i

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.yCoordinateChartOfDir1_coord1
    (p : AffPlane F 3) (h : p.dir1 1 ≠ 0) (s t : F) :
    (p.yCoordinateChartOfDir1.pointAt ![s, t]) 1 = s := by
  simp [AffPlane.yCoordinateChartOfDir1, AffPlane.pointAt]
  field_simp [h]
  ring

theorem AffPlane.yCoordinateChartOfDir1_points
    (p : AffPlane F 3) (h : p.dir1 1 ≠ 0) :
    p.yCoordinateChartOfDir1.points = p.points := by
  ext x
  rw [AffPlane.mem_points, AffPlane.mem_points]
  constructor
  · rintro ⟨st, hst⟩
    refine ⟨![(-p.base 1 + st 0 - st 1 * p.dir2 1) * (p.dir1 1)⁻¹, st 1], ?_⟩
    rw [← hst]
    ext i
    fin_cases i <;> simp [AffPlane.yCoordinateChartOfDir1, AffPlane.pointAt] <;>
      field_simp [h] <;> ring
  · rintro ⟨st, hst⟩
    refine ⟨![p.pointAt st 1, st 1], ?_⟩
    rw [← hst]
    ext i
    fin_cases i <;> simp [AffPlane.yCoordinateChartOfDir1, AffPlane.pointAt] <;>
      field_simp [h] <;> ring

omit [Fintype F] [DecidableEq F] in
/-- A chart for the same plane whose first parameter is ambient coordinate `1`,
when the second original direction has nonzero coordinate `1`. -/
noncomputable def AffPlane.yCoordinateChartOfDir2 (p : AffPlane F 3) :
    AffPlane F 3 where
  base := p.pointAt ![0, -p.base 1 * (p.dir2 1)⁻¹]
  dir1 := fun i => (p.dir2 1)⁻¹ * p.dir2 i
  dir2 := fun i => p.dir1 i - p.dir1 1 * (p.dir2 1)⁻¹ * p.dir2 i

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.yCoordinateChartOfDir2_coord1
    (p : AffPlane F 3) (h : p.dir2 1 ≠ 0) (s t : F) :
    (p.yCoordinateChartOfDir2.pointAt ![s, t]) 1 = s := by
  simp [AffPlane.yCoordinateChartOfDir2, AffPlane.pointAt]
  field_simp [h]
  ring

theorem AffPlane.yCoordinateChartOfDir2_points
    (p : AffPlane F 3) (h : p.dir2 1 ≠ 0) :
    p.yCoordinateChartOfDir2.points = p.points := by
  ext x
  rw [AffPlane.mem_points, AffPlane.mem_points]
  constructor
  · rintro ⟨st, hst⟩
    refine ⟨![st 1, (-p.base 1 + st 0 - st 1 * p.dir1 1) * (p.dir2 1)⁻¹], ?_⟩
    rw [← hst]
    ext i
    fin_cases i <;> simp [AffPlane.yCoordinateChartOfDir2, AffPlane.pointAt] <;>
      field_simp [h] <;> ring
  · rintro ⟨st, hst⟩
    refine ⟨![p.pointAt st 1, st 0], ?_⟩
    rw [← hst]
    ext i
    fin_cases i <;> simp [AffPlane.yCoordinateChartOfDir2, AffPlane.pointAt] <;>
      field_simp [h] <;> ring

theorem AffPlane.exists_yCoordinateChart_of_indep_dirSpan_ne_yStack
    (p : AffPlane F 3) (hp : p.Indep)
    (hne : p.dirSpan ≠
      (RS97PlaneSet.yStackDirection (F := F) : Submodule F (Fin 3 → F))) :
    ∃ q : AffPlane F 3,
      q.points = p.points ∧ ∀ b t : F, q.pointAt ![b, t] 1 = b := by
  rcases p.dir1_coord1_ne_zero_or_dir2_coord1_ne_zero_of_indep_dirSpan_ne_yStack
      hp hne with h1 | h2
  · exact ⟨p.yCoordinateChartOfDir1, p.yCoordinateChartOfDir1_points h1,
      fun b t => p.yCoordinateChartOfDir1_coord1 h1 b t⟩
  · exact ⟨p.yCoordinateChartOfDir2, p.yCoordinateChartOfDir2_points h2,
      fun b t => p.yCoordinateChartOfDir2_coord1 h2 b t⟩

theorem RS97PlaneSet.exists_yCoordinateTargetChart_of_direction_ne_yStack
    {P : RS97PlaneSet F 3}
    (hdir : RS97PlaneSet.direction P ≠ RS97PlaneSet.yStackDirection (F := F)) :
    ∃ p : AffPlane F 3,
      p.points = P.1 ∧ ∀ b t : F, p.pointAt ![b, t] 1 = b := by
  have hspan_ne :
      (P.chart : AffPlane F 3).dirSpan ≠
        (RS97PlaneSet.yStackDirection (F := F) : Submodule F (Fin 3 → F)) := by
    intro hspan
    exact hdir (Subtype.ext hspan)
  rcases AffPlane.exists_yCoordinateChart_of_indep_dirSpan_ne_yStack
      (P.chart : AffPlane F 3) P.chart.property hspan_ne with ⟨p, hpts, hcoord⟩
  exact ⟨p, by rw [hpts, RS97PlaneSet.chart_points P], hcoord⟩

omit [Fintype F] [DecidableEq F] in
/-- The direction of an exact plane-plane intersection line lies in the left
endpoint plane's direction span. -/
theorem AffPlane.lineIntersection_line_dir_mem_left {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d} (hline : p.lineIntersection q ℓ) :
    ℓ.dir ∈ p.dirSpan := by
  have h0ℓ : ℓ.mem (ℓ.pointAt 0) := ⟨0, rfl⟩
  have h1ℓ : ℓ.mem (ℓ.pointAt 1) := ⟨1, rfl⟩
  have h0p : p.mem (ℓ.pointAt 0) := ((hline.2 (ℓ.pointAt 0)).mp h0ℓ).1
  have h1p : p.mem (ℓ.pointAt 1) := ((hline.2 (ℓ.pointAt 1)).mp h1ℓ).1
  have hsub : ℓ.pointAt 1 - ℓ.pointAt 0 ∈ p.dirSpan :=
    p.sub_mem_dirSpan_of_mem h0p h1p
  have hdir_eq : ℓ.pointAt 1 - ℓ.pointAt 0 = ℓ.dir := by
    ext i
    simp [AffLine.pointAt, Pi.sub_apply]
  rwa [hdir_eq] at hsub

omit [Fintype F] [DecidableEq F] in
/-- The direction of an exact plane-plane intersection line lies in the right
endpoint plane's direction span. -/
theorem AffPlane.lineIntersection_line_dir_mem_right {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d} (hline : p.lineIntersection q ℓ) :
    ℓ.dir ∈ q.dirSpan := by
  have h0ℓ : ℓ.mem (ℓ.pointAt 0) := ⟨0, rfl⟩
  have h1ℓ : ℓ.mem (ℓ.pointAt 1) := ⟨1, rfl⟩
  have h0q : q.mem (ℓ.pointAt 0) := ((hline.2 (ℓ.pointAt 0)).mp h0ℓ).2
  have h1q : q.mem (ℓ.pointAt 1) := ((hline.2 (ℓ.pointAt 1)).mp h1ℓ).2
  have hsub : ℓ.pointAt 1 - ℓ.pointAt 0 ∈ q.dirSpan :=
    q.sub_mem_dirSpan_of_mem h0q h1q
  have hdir_eq : ℓ.pointAt 1 - ℓ.pointAt 0 = ℓ.dir := by
    ext i
    simp [AffLine.pointAt, Pi.sub_apply]
  rwa [hdir_eq] at hsub

omit [Fintype F] [DecidableEq F] in
/--
Two independent affine planes in `F³` with distinct direction spans and a shared
point intersect exactly in a nondegenerate affine line.

This strengthens `distinct_indep_planes_share_line`, which supplies
a nonzero common direction; the dimension count here also shows that every
common point differs from the base point by a scalar multiple of that direction.
-/
theorem exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne
    {p q : AffPlane F 3} {x : Fin 3 → F}
    (hp : p.Indep) (hq : q.Indep) (hpx : p.mem x) (hqx : q.mem x)
    (hne : p.dirSpan ≠ q.dirSpan) :
    ∃ ℓ : AffLine F 3, p.lineIntersection q ℓ := by
  let s := p.dirSpan
  let t := q.dirSpan
  have hs : Module.finrank F s = 2 := p.dirSpan_finrank_eq_of_indep hp
  have ht : Module.finrank F t = 2 := q.dirSpan_finrank_eq_of_indep hq
  have hne_st : s ≠ t := hne
  have hpos := finrank_inf_pos_of_distinct_two_dim (F := F) hs ht hne_st
  have hinf_le_s : Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) ≤ 2 := by
    have hle : Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) ≤
        Module.finrank F s :=
      Submodule.finrank_mono inf_le_left
    rwa [hs] at hle
  have hinf_ne_two : Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) ≠ 2 := by
    intro hinf2
    apply hne_st
    have his : (s ⊓ t : Submodule F (Fin 3 → F)) = s :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hinf2, hs])
    have hit : (s ⊓ t : Submodule F (Fin 3 → F)) = t :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hinf2, ht])
    exact his.symm.trans hit
  have hinf : Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) = 1 := by
    omega
  obtain ⟨u, hu0, hus, hut⟩ := exists_shared_dir_of_distinct_two_dim hs ht hne_st
  have huinf : u ∈ (s ⊓ t : Submodule F (Fin 3 → F)) := ⟨hus, hut⟩
  have hspan_le : F ∙ u ≤ (s ⊓ t : Submodule F (Fin 3 → F)) := by
    rw [Submodule.span_le]
    intro v hv
    simp at hv
    rw [hv]
    exact huinf
  have hspan_eq : F ∙ u = (s ⊓ t : Submodule F (Fin 3 → F)) := by
    refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
    rw [finrank_span_singleton hu0, hinf]
  let ℓ : AffLine F 3 := { base := x, dir := u }
  have hℓnondeg : ℓ.Nondegenerate := by
    by_contra hdeg
    apply hu0
    funext i
    by_contra hi
    exact hdeg ⟨i, hi⟩
  refine ⟨ℓ, hℓnondeg, ?_⟩
  intro y
  constructor
  · rintro ⟨c, hcy⟩
    have hpoint : ℓ.pointAt c = x + c • u := by
      ext i
      simp [ℓ, AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hyp : p.mem y := by
      rw [← hcy, hpoint]
      obtain ⟨sx, hsx⟩ := hpx
      exact p.mem_add_smul_of_mem_dirSpan hsx hus c
    have hyq : q.mem y := by
      rw [← hcy, hpoint]
      obtain ⟨sx, hsx⟩ := hqx
      exact q.mem_add_smul_of_mem_dirSpan hsx hut c
    exact ⟨hyp, hyq⟩
  · rintro ⟨hyp, hyq⟩
    have hys : y - x ∈ s := p.sub_mem_dirSpan_of_mem hpx hyp
    have hyt : y - x ∈ t := q.sub_mem_dirSpan_of_mem hqx hyq
    have hyinf : y - x ∈ (s ⊓ t : Submodule F (Fin 3 → F)) := ⟨hys, hyt⟩
    have hyspan : y - x ∈ F ∙ u := by
      rw [hspan_eq]
      exact hyinf
    rw [Submodule.mem_span_singleton] at hyspan
    obtain ⟨c, hc⟩ := hyspan
    refine ⟨c, ?_⟩
    ext i
    have hci := congrFun hc i
    simp [ℓ, AffLine.pointAt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hci ⊢
    rw [hci]
    ring

omit [DecidableEq F] in
/--
Two independent plane charts in `F³` representing different point sets and not
intersecting by a line have no common point.
-/
theorem AffPlane.not_exists_common_point_of_indep_of_points_ne_of_not_intersectByLine
    [DecidableEq (Fin 3 → F)] {p q : AffPlane F 3}
    (hp : p.Indep) (hq : q.Indep) (hpoints : p.points ≠ q.points)
    (hnot : ¬ p.intersectByLine q) :
    ¬ ∃ x : Fin 3 → F, p.mem x ∧ q.mem x := by
  rintro ⟨x, hpx, hqx⟩
  by_cases hspan : p.dirSpan = q.dirSpan
  · exact hpoints (AffPlane.points_eq_of_dirSpan_eq_of_shared_point hpx hqx hspan)
  · obtain ⟨ℓ, hline⟩ :=
      exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne hp hq hpx hqx hspan
    exact hnot ⟨ℓ, hline⟩

omit [DecidableEq F] in
/--
For distinct geometric planes, a non-sampled pair has vacuous intersection
agreement.
-/
theorem planesAgreeOnInter_of_not_intersectByLine_of_indep_of_points_ne
    [DecidableEq (Fin 3 → F)]
    {Tp Tq : MvPolynomial (Fin 2) F} {p q : AffPlane F 3}
    (hp : p.Indep) (hq : q.Indep) (hpoints : p.points ≠ q.points)
    (hnot : ¬ p.intersectByLine q) :
    planesAgreeOnInter Tp Tq p q := by
  have hcommon :=
    AffPlane.not_exists_common_point_of_indep_of_points_ne_of_not_intersectByLine
      hp hq hpoints hnot
  intro x st su hst hsu
  exfalso
  exact hcommon ⟨x, ⟨st, hst⟩, ⟨su, hsu⟩⟩

omit [Fintype F] [DecidableEq F] in
/--
A genuine third plane that meets the endpoint intersection chart and is not
direction-parallel to either endpoint is not in the Claim 3 bad-geometry event.
-/
theorem not_planePairGraphBadGeometry_of_indep_of_transverse_of_meetsIntersectionChart
    {p q w : AffPlane F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hp : p.Indep) (hq : q.Indep) (hw : w.Indep)
    (hpw_span : p.dirSpan ≠ w.dirSpan) (hwq_span : w.dirSpan ≠ q.dirSpan)
    (hmeet : planeMeetsIntersectionChart p ℓp w) :
    ¬ planePairGraphBadGeometry p q ℓp w := by
  rcases hmeet with ⟨t, hwx⟩
  let x := p.pointAt (ℓp.pointAt t)
  have hpx : p.mem x := ⟨ℓp.pointAt t, rfl⟩
  have hqx : q.mem x := ⟨ℓq.pointAt t, (hcharts.samePoint t).symm⟩
  obtain ⟨ℓpw, hpw_line⟩ :=
    exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne
      hp hw hpx hwx hpw_span
  obtain ⟨ℓwq, hwq_line⟩ :=
    exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne
      hw hq hwx hqx hwq_span
  have hpw_inter : p.intersectByLine w := ⟨ℓpw, hpw_line⟩
  have hwq_inter : w.intersectByLine q := ⟨ℓwq, hwq_line⟩
  intro hbad
  rcases hbad with hbad | hbad | hmiss
  · exact hbad.2 hpw_inter
  · exact hbad.2 hwq_inter
  · exact hmiss ⟨t, hwx⟩

omit [Fintype F] [DecidableEq F] in
/--
For genuine planes, Claim 3 bad geometry can only occur if the third plane
misses the endpoint line chart or is direction-parallel to one endpoint.
-/
theorem planePairGraphBadGeometry_imp_miss_or_dirSpan_eq
    {p q w : AffPlane F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hp : p.Indep) (hq : q.Indep) (hw : w.Indep)
    (hbad : planePairGraphBadGeometry p q ℓp w) :
    ¬ planeMeetsIntersectionChart p ℓp w ∨ p.dirSpan = w.dirSpan ∨ w.dirSpan = q.dirSpan := by
  by_cases hmeet : planeMeetsIntersectionChart p ℓp w
  · by_cases hpw_span : p.dirSpan = w.dirSpan
    · exact Or.inr (Or.inl hpw_span)
    · by_cases hwq_span : w.dirSpan = q.dirSpan
      · exact Or.inr (Or.inr hwq_span)
      · exact False.elim
          (not_planePairGraphBadGeometry_of_indep_of_transverse_of_meetsIntersectionChart
            hcharts hp hq hw hpw_span hwq_span hmeet hbad)
  · exact Or.inl hmeet

omit [Fintype F] [DecidableEq F] in
/--
For independent third-plane charts, the whole Claim 3 bad-geometry event is
covered by the single event that the third plane is parallel to the endpoint
intersection line.
-/
theorem planePairGraphBadGeometry_indep_imp_line_dir_mem_dirSpan
    {p q w : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ)
    (hp : p.Indep) (hq : q.Indep) (hw : w.Indep)
    (hbad : planePairGraphBadGeometry p q ℓp w) :
    ℓ.dir ∈ w.dirSpan := by
  rcases planePairGraphBadGeometry_imp_miss_or_dirSpan_eq hcharts hp hq hw hbad with
    hmiss | hpw_span | hwq_span
  · have hmiss_line : ¬ ∃ t : F, w.mem (ℓ.pointAt t) := by
      intro hmeet
      exact hmiss ((planeMeetsIntersectionChart_iff_exists_line_point_mem hcharts hline).mpr hmeet)
    exact line_dir_mem_dirSpan_of_indep_of_misses_line hw hline.1 hmiss_line
  · have hℓp : ℓ.dir ∈ p.dirSpan := AffPlane.lineIntersection_line_dir_mem_left hline
    rwa [hpw_span] at hℓp
  · have hℓq : ℓ.dir ∈ q.dirSpan := AffPlane.lineIntersection_line_dir_mem_right hline
    rwa [hwq_span]

/--
Sharp independent-chart form of the Claim 3 bad-geometry count.
-/
theorem eventProb_affPlane_indep_badGeometry_le_inv_card
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ)
    (hp : p.Indep) (hq : q.Indep) :
    eventProb (fun w : AffPlane F 3 => w.Indep ∧ planePairGraphBadGeometry p q ℓp w) ≤
      1 / (Fintype.card F : ℝ) := by
  refine (Probability.eventProb_mono ?_).trans
    (eventProb_affPlane_line_dir_mem_dirSpan_le_inv_card (F := F) ℓ hline.1)
  intro w hw
  exact planePairGraphBadGeometry_indep_imp_line_dir_mem_dirSpan
    hcharts hline hp hq hw.1 hw.2

/--
Conditioned genuine-chart form of the Claim 3 bad-geometry count.  After
restricting the third raw chart to independent affine planes, the sharp
`1 / |F|` raw numerator bound survives with only the explicit conditioning loss
coming from the `≤ 1 / |F|` degenerate-chart probability.
-/
theorem conditionalEventProb_affPlane_indep_badGeometry_le_two_inv_card
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ)
    (hp : p.Indep) (hq : q.Indep) :
    conditionalEventProb (fun w : AffPlane F 3 => w.Indep)
      (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) ≤
        2 / (Fintype.card F : ℝ) := by
  have hraw := eventProb_affPlane_indep_badGeometry_le_inv_card hcharts hline hp hq
  have hq_two_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_two : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_two_nat
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by nlinarith
  have hinv_le_half : 1 / (Fintype.card F : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hq_pos]
    norm_num
    nlinarith
  have hnot := (eventProb_affPlane_not_indep_le_inv_card (F := F)).trans hinv_le_half
  have hcond := conditionalEventProb_le_two_mul_of_eventProb_and_not_space_le_half
    (space := fun w : AffPlane F 3 => w.Indep)
    (event := fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w)
    hraw hnot
  have htwo : 2 * (1 / (Fintype.card F : ℝ)) = 2 / (Fintype.card F : ℝ) := by
    ring
  rwa [htwo] at hcond

/--
The same conditioned bad-geometry estimate expressed over the `RS97Plane`
subtype of independent affine-plane charts.
-/
theorem eventProb_RS97Plane_badGeometry_le_two_inv_card
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ)
    (hp : p.Indep) (hq : q.Indep) :
    eventProb (fun w : RS97Plane F 3 =>
      planePairGraphBadGeometry p q ℓp (w : AffPlane F 3)) ≤
        2 / (Fintype.card F : ℝ) := by
  classical
  change eventProb (fun w : {w : AffPlane F 3 // w.Indep} =>
    planePairGraphBadGeometry p q ℓp w.1) ≤ 2 / (Fintype.card F : ℝ)
  have hEq := eventProb_subtype_eq_conditionalEventProb
    (space := fun w : AffPlane F 3 => w.Indep)
    (event := fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w)
  exact hEq.trans_le
    (conditionalEventProb_affPlane_indep_badGeometry_le_two_inv_card hcharts hline hp hq)

omit [DecidableEq F] in
/--
Event-level form for the genuine-plane sampler: bad geometry is bounded by the
miss event plus the two endpoint-parallel direction events.
-/
theorem eventProb_RS97Plane_badGeometry_le_miss_add_dirSpan_eq
    {p q : AffPlane F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hp : p.Indep) (hq : q.Indep) :
    eventProb (fun w : RS97Plane F 3 => planePairGraphBadGeometry p q ℓp (w : AffPlane F 3)) ≤
      eventProb (fun w : RS97Plane F 3 =>
        ¬ planeMeetsIntersectionChart p ℓp (w : AffPlane F 3)) +
        eventProb (fun w : RS97Plane F 3 => p.dirSpan = (w : AffPlane F 3).dirSpan) +
          eventProb (fun w : RS97Plane F 3 => (w : AffPlane F 3).dirSpan = q.dirSpan) := by
  have hcover : ∀ w : RS97Plane F 3,
      planePairGraphBadGeometry p q ℓp (w : AffPlane F 3) →
        (¬ planeMeetsIntersectionChart p ℓp (w : AffPlane F 3)) ∨
          p.dirSpan = (w : AffPlane F 3).dirSpan ∨
            (w : AffPlane F 3).dirSpan = q.dirSpan := by
    intro w hbad
    exact planePairGraphBadGeometry_imp_miss_or_dirSpan_eq hcharts hp hq w.property hbad
  exact Probability.eventProb_union3_le
    (Bad := fun w : RS97Plane F 3 => planePairGraphBadGeometry p q ℓp (w : AffPlane F 3))
    (A := fun w : RS97Plane F 3 => ¬ planeMeetsIntersectionChart p ℓp (w : AffPlane F 3))
    (B := fun w : RS97Plane F 3 => p.dirSpan = (w : AffPlane F 3).dirSpan)
    (C := fun w : RS97Plane F 3 => (w : AffPlane F 3).dirSpan = q.dirSpan)
    hcover

omit [Fintype F] [DecidableEq F] in
/--
Independent endpoint-plane charts admit aligned coordinate lines for their
ambient line intersection.  The construction takes preimages of two distinct
ambient line points in each endpoint chart and uses affine linearity; coordinate
injectivity supplies the `covers` field for arbitrary witnesses.
-/
theorem exists_intersectionLineCharts_of_lineIntersection_of_indep {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d}
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    ∃ ℓp ℓq : AffLine F 2, IntersectionLineCharts p q ℓp ℓq := by
  have hℓ0 : ℓ.mem (ℓ.pointAt 0) := ⟨0, rfl⟩
  have hℓ1 : ℓ.mem (ℓ.pointAt 1) := ⟨1, rfl⟩
  obtain ⟨sp0, hsp0⟩ := ((hline.2 (ℓ.pointAt 0)).mp hℓ0).1
  obtain ⟨sq0, hsq0⟩ := ((hline.2 (ℓ.pointAt 0)).mp hℓ0).2
  obtain ⟨sp1, hsp1⟩ := ((hline.2 (ℓ.pointAt 1)).mp hℓ1).1
  obtain ⟨sq1, hsq1⟩ := ((hline.2 (ℓ.pointAt 1)).mp hℓ1).2
  let ℓp : AffLine F 2 := { base := sp0, dir := fun i => sp1 i - sp0 i }
  let ℓq : AffLine F 2 := { base := sq0, dir := fun i => sq1 i - sq0 i }
  have hp_param : ∀ t : F, p.pointAt (ℓp.pointAt t) = ℓ.pointAt t := by
    intro t
    ext i
    have h0 := congrFun hsp0 i
    have h1 := congrFun hsp1 i
    calc
      p.pointAt (ℓp.pointAt t) i =
          (1 - t) * p.pointAt sp0 i + t * p.pointAt sp1 i := by
            simp [ℓp, AffLine.pointAt, AffPlane.pointAt]
            ring
      _ = (1 - t) * ℓ.pointAt 0 i + t * ℓ.pointAt 1 i := by
            rw [h0, h1]
      _ = ℓ.pointAt t i := by
            simp [AffLine.pointAt]
            ring
  have hq_param : ∀ t : F, q.pointAt (ℓq.pointAt t) = ℓ.pointAt t := by
    intro t
    ext i
    have h0 := congrFun hsq0 i
    have h1 := congrFun hsq1 i
    calc
      q.pointAt (ℓq.pointAt t) i =
          (1 - t) * q.pointAt sq0 i + t * q.pointAt sq1 i := by
            simp [ℓq, AffLine.pointAt, AffPlane.pointAt]
            ring
      _ = (1 - t) * ℓ.pointAt 0 i + t * ℓ.pointAt 1 i := by
            rw [h0, h1]
      _ = ℓ.pointAt t i := by
            simp [AffLine.pointAt]
            ring
  refine ⟨ℓp, ℓq, ?_⟩
  constructor
  · intro t
    exact (hp_param t).trans (hq_param t).symm
  · intro x st su hst hsu
    have hxline : ℓ.mem x := (hline.2 x).mpr ⟨⟨st, hst⟩, ⟨su, hsu⟩⟩
    obtain ⟨t, ht⟩ := hxline
    refine ⟨t, ?_, ?_⟩
    · exact p.pointAt_injective_of_indep hp ((hp_param t).trans (ht.trans hst.symm))
    · exact q.pointAt_injective_of_indep hq ((hq_param t).trans (ht.trans hsu.symm))

/--
Claim 3 incidence core for genuine endpoint planes: choose aligned
endpoint charts for the ambient intersection line; then an independent random
third plane misses that line with probability at most `1 / |F|`.
-/
theorem exists_intersectionLineCharts_indep_missesIntersectionChart_le_inv_card
    {p q : AffPlane F 3} {ℓ : AffLine F 3}
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    ∃ ℓp ℓq : AffLine F 2,
      IntersectionLineCharts p q ℓp ℓq ∧
        eventProb (fun w : AffPlane F 3 =>
          w.Indep ∧ ¬ planeMeetsIntersectionChart p ℓp w) ≤
          1 / (Fintype.card F : ℝ) := by
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep hp hq hline
  exact ⟨ℓp, ℓq, hcharts,
    eventProb_affPlane_indep_missesIntersectionChart_le_inv_card hcharts hline⟩

/--
Independent-chart form of the residual Claim 3 bad-geometry bound.
-/
theorem exists_intersectionLineCharts_indep_badGeometry_le_inv_card
    {p q : AffPlane F 3} {ℓ : AffLine F 3}
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    ∃ ℓp ℓq : AffLine F 2,
      IntersectionLineCharts p q ℓp ℓq ∧
        eventProb (fun w : AffPlane F 3 =>
          w.Indep ∧ planePairGraphBadGeometry p q ℓp w) ≤
          1 / (Fintype.card F : ℝ) := by
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep hp hq hline
  exact ⟨ℓp, ℓq, hcharts,
    eventProb_affPlane_indep_badGeometry_le_inv_card hcharts hline hp hq⟩

/--
Conditioned genuine-chart version of the same Claim 3 bound: choose aligned
intersection charts, then condition the third raw affine-plane chart on being
independent.  This is the chart-sampler analogue of the paper's genuine
`S₂` third-plane count; it pays the explicit conditioning factor `2`.
-/
theorem exists_intersectionLineCharts_conditioned_badGeometry_le_two_inv_card_of_indep
    {p q : AffPlane F 3} {ℓ : AffLine F 3}
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    ∃ ℓp ℓq : AffLine F 2,
      IntersectionLineCharts p q ℓp ℓq ∧
        conditionalEventProb (fun w : AffPlane F 3 => w.Indep)
          (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) ≤
          2 / (Fintype.card F : ℝ) := by
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep hp hq hline
  exact ⟨ℓp, ℓq, hcharts,
    conditionalEventProb_affPlane_indep_badGeometry_le_two_inv_card
      hcharts hline hp hq⟩

/--
Claim 3 with the third plane restricted to genuine independent charts.  This is
the paper's local argument before converting between the concrete chart sampler
and the genuine `S₂` plane sampler: a common neighbour must either hit the
small endpoint agreement set or fall into the sharp independent bad-geometry
event.
-/
theorem PlaneTableDegreeLE.eventProb_indep_commonNeighbor_planePairGraphEdge_le_alphaPlus
    {r : ℕ} {T : AffPlane F 3 → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hp : p.Indep) (hq : q.Indep)
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    eventProb (fun w : AffPlane F 3 =>
      w.Indep ∧ planePairGraphEdge T p w ∧ planePairGraphEdge T w q) ≤
        (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
  have hcover :
      ∀ w : AffPlane F 3,
        w.Indep ∧ planePairGraphEdge T p w ∧ planePairGraphEdge T w q →
          planeMeetsTwoLineAgreeSet T p q ℓp ℓq w ∨
            (w.Indep ∧ planePairGraphBadGeometry p q ℓp w) ∨ False := by
    intro w hw
    by_cases hbad : planePairGraphBadGeometry p q ℓp w
    · exact Or.inr (Or.inl ⟨hw.1, hbad⟩)
    · have hpw_ne : p ≠ w := by
        intro hpw
        exact hnot (by simpa [hpw] using hw.2.2)
      have hwq_ne : w ≠ q := by
        intro hwq
        exact hnot (by simpa [hwq] using hw.2.1)
      have hpw_inter : p.intersectByLine w := by
        by_contra hpw
        exact hbad (Or.inl ⟨hpw_ne, hpw⟩)
      have hwq_inter : w.intersectByLine q := by
        by_contra hwq
        exact hbad (Or.inr (Or.inl ⟨hwq_ne, hwq⟩))
      have hmeet : planeMeetsIntersectionChart p ℓp w := by
        by_contra hmiss
        exact hbad (Or.inr (Or.inr hmiss))
      exact Or.inl
        (planeMeetsTwoLineAgreeSet_of_meetsIntersectionChart_of_not_disagree
          hmeet
          (not_planeMeetsTwoLineDisagreeSet_of_sampled_graph_common_neighbor hcharts
            hpw_ne hpw_inter hwq_ne hwq_inter hw.2.1 hw.2.2))
  have hdecomp := Probability.eventProb_union3_le
    (Bad := fun w : AffPlane F 3 =>
      w.Indep ∧ planePairGraphEdge T p w ∧ planePairGraphEdge T w q)
    (A := fun w : AffPlane F 3 => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w)
    (B := fun w : AffPlane F 3 => w.Indep ∧ planePairGraphBadGeometry p q ℓp w)
    (C := fun _w : AffPlane F 3 => False) hcover
  have hagree :=
    hT.eventProb_planeMeetsTwoLineAgreeSet_le_of_not_planePairGraphEdge
      hline hcharts hnot
  have hbad := eventProb_affPlane_indep_badGeometry_le_inv_card hcharts hline hp hq
  have hfalse :
      eventProb (fun _w : AffPlane F 3 => False) = 0 := by
    simp
  nlinarith

/--
Conditioned genuine-chart form of Claim 3's common-neighbour estimate: the
independent-third-plane argument viewed under the sampler that first
conditions a raw third chart on being independent.  The sharp form over geometric
`S₂` planes is `eventProb_RS97PlaneSet_badGeometry_le_inv_card` and its consequences.
-/
theorem PlaneTableDegreeLE.conditionalEventProb_indep_commonNeighbor_planePairGraphEdge_le_two_mul
    {r : ℕ} {T : AffPlane F 3 → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hp : p.Indep) (hq : q.Indep)
    (hline : p.lineIntersection q ℓ)
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hnot : ¬ planePairGraphEdge T p q) :
    conditionalEventProb (fun w : AffPlane F 3 => w.Indep)
      (fun w : AffPlane F 3 => planePairGraphEdge T p w ∧ planePairGraphEdge T w q) ≤
        2 * ((r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) := by
  have hraw :=
    hT.eventProb_indep_commonNeighbor_planePairGraphEdge_le_alphaPlus
      hp hq hline hcharts hnot
  have hq_two_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_two : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_two_nat
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by nlinarith
  have hinv_le_half : 1 / (Fintype.card F : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hq_pos]
    norm_num
    nlinarith
  have hnot_indep :=
    (eventProb_affPlane_not_indep_le_inv_card (F := F)).trans hinv_le_half
  have hcond := conditionalEventProb_le_two_mul_of_eventProb_and_not_space_le_half
    (space := fun w : AffPlane F 3 => w.Indep)
    (event := fun w : AffPlane F 3 =>
      planePairGraphEdge T p w ∧ planePairGraphEdge T w q)
    hraw hnot_indep
  exact hcond

/--
Raw-chart bad-geometry count for independent endpoints.  Compared with the
paper's genuine-plane sampler, the raw `AffPlane` sampler pays one extra
`1 / |F|` for degenerate third-plane charts.
-/
theorem eventProb_affPlane_badGeometry_le_two_inv_card_of_indep_endpoints
    {p q : AffPlane F 3} {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) (hline : p.lineIntersection q ℓ)
    (hp : p.Indep) (hq : q.Indep) :
    eventProb (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) ≤
      2 / (Fintype.card F : ℝ) := by
  have hcover :=
    Probability.eventProb_union3_le
      (Bad := fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w)
      (A := fun w : AffPlane F 3 => ¬ w.Indep)
      (B := fun w : AffPlane F 3 => w.Indep ∧ planePairGraphBadGeometry p q ℓp w)
      (C := fun _w : AffPlane F 3 => False)
      (by
        intro w hbad
        by_cases hw : w.Indep
        · exact Or.inr (Or.inl ⟨hw, hbad⟩)
        · exact Or.inl hw)
  have hnonindep := eventProb_affPlane_not_indep_le_inv_card (F := F)
  have hindep :=
    eventProb_affPlane_indep_badGeometry_le_inv_card hcharts hline hp hq
  have hfalse :
      eventProb (fun _w : AffPlane F 3 => False) = 0 := by
    simp
  have hsum :
      eventProb (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) ≤
        1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
    nlinarith
  have htwo :
      1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) =
        2 / (Fintype.card F : ℝ) := by
    ring
  rwa [htwo] at hsum

/--
Raw-chart Claim 3 incidence form with independent endpoint planes: the
raw-sampler analogue of the geometric `S₂` bound, with the extra
degenerate-chart cost made explicit rather than hidden in a hypothesis.
-/
theorem exists_intersectionLineCharts_badGeometry_le_two_inv_card_of_indep
    {p q : AffPlane F 3} {ℓ : AffLine F 3}
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    ∃ ℓp ℓq : AffLine F 2,
      IntersectionLineCharts p q ℓp ℓq ∧
        eventProb (fun w : AffPlane F 3 => planePairGraphBadGeometry p q ℓp w) ≤
          2 / (Fintype.card F : ℝ) := by
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep hp hq hline
  exact ⟨ℓp, ℓq, hcharts,
    eventProb_affPlane_badGeometry_le_two_inv_card_of_indep_endpoints
      hcharts hline hp hq⟩

/--
Claim 3 assembled for independent endpoint charts under the raw `AffPlane`
sampler.  The only loss beyond the paper's `alpha+` is the explicit extra
`1 / |F|` paid for degenerate third-plane charts.
-/
theorem PlaneTableDegreeLE.commonNeighborProb_planePairGraphEdge_le_alpha_add_two_inv_card
    {r : ℕ} {T : AffPlane F 3 → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r)
    {p q : AffPlane F 3} (hp : p.Indep) (hq : q.Indep)
    (hnot : ¬ planePairGraphEdge T p q) :
    commonNeighborProb (planePairGraphEdge T) p q ≤
      (r : ℝ) / (Fintype.card F : ℝ) + 2 / (Fintype.card F : ℝ) := by
  obtain ⟨_hpq, hinter, _hreject⟩ := not_planePairGraphEdge_iff.mp hnot
  obtain ⟨ℓ, hline⟩ := hinter
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep hp hq hline
  rw [commonNeighborProb_eq_eventProb]
  have hdecomp := Probability.eventProb_union3_le
    (Bad := fun w : AffPlane F 3 =>
      planePairGraphEdge T p w ∧ planePairGraphEdge T w q)
    (A := fun w : AffPlane F 3 => ¬ w.Indep)
    (B := fun w : AffPlane F 3 =>
      w.Indep ∧ planePairGraphEdge T p w ∧ planePairGraphEdge T w q)
    (C := fun _w : AffPlane F 3 => False)
    (by
      intro w hw
      by_cases hindep : w.Indep
      · exact Or.inr (Or.inl ⟨hindep, hw⟩)
      · exact Or.inl hindep)
  have hnonindep := eventProb_affPlane_not_indep_le_inv_card (F := F)
  have hindep :=
    hT.eventProb_indep_commonNeighbor_planePairGraphEdge_le_alphaPlus
      hp hq hline hcharts hnot
  have hfalse :
      eventProb (fun _w : AffPlane F 3 => False) = 0 := by
    simp
  have hdecomp' :
      eventProb (fun w : AffPlane F 3 =>
        planePairGraphEdge T p w ∧ planePairGraphEdge T w q) ≤
          eventProb (fun w : AffPlane F 3 => ¬ w.Indep) +
            eventProb (fun w : AffPlane F 3 =>
              w.Indep ∧ planePairGraphEdge T p w ∧ planePairGraphEdge T w q) := by
    simpa [hfalse, add_assoc] using hdecomp
  have hsum :
      eventProb (fun w : AffPlane F 3 =>
        planePairGraphEdge T p w ∧ planePairGraphEdge T w q) ≤
          1 / (Fintype.card F : ℝ) +
            ((r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) := by
    nlinarith
  have htarget :
      1 / (Fintype.card F : ℝ) +
          ((r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) =
        (r : ℝ) / (Fintype.card F : ℝ) + 2 / (Fintype.card F : ℝ) := by
    ring
  nlinarith

/--
Raw-chart `BetaBoundLe` for the graph that treats non-genuine endpoint charts as
vacuous edges.  This states the Claim 3 local argument in a form where
non-edges automatically have independent endpoint planes; compared with the
paper's Claim 3 over the geometric `S₂` sampler it pays an extra `1 / |F|`.
-/
theorem PlaneTableDegreeLE.betaBound_genuineEndpointPlanePairGraphEdge_le_alpha_add_two_inv_card
    {r : ℕ} {T : AffPlane F 3 → MvPolynomial (Fin 2) F} (hT : PlaneTableDegreeLE T r) :
    BetaBoundLe (genuineEndpointPlanePairGraphEdge T)
      ((r : ℝ) / (Fintype.card F : ℝ) + 2 / (Fintype.card F : ℝ)) := by
  intro p q hnot
  have hp : p.Indep := by
    by_contra hp
    exact hnot (Or.inl hp)
  have hq : q.Indep := by
    by_contra hq
    exact hnot (Or.inr (Or.inl hq))
  have hgraph_not : ¬ planePairGraphEdge T p q := by
    intro hgraph
    exact hnot (Or.inr (Or.inr hgraph))
  obtain ⟨_hpq, hinter, _hreject⟩ := not_planePairGraphEdge_iff.mp hgraph_not
  obtain ⟨ℓ, hline⟩ := hinter
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep hp hq hline
  rw [commonNeighborProb_eq_eventProb]
  have hdecomp := Probability.eventProb_union3_le
    (Bad := fun w : AffPlane F 3 =>
      genuineEndpointPlanePairGraphEdge T p w ∧
        genuineEndpointPlanePairGraphEdge T w q)
    (A := fun w : AffPlane F 3 => ¬ w.Indep)
    (B := fun w : AffPlane F 3 =>
      w.Indep ∧ planePairGraphEdge T p w ∧ planePairGraphEdge T w q)
    (C := fun _w : AffPlane F 3 => False)
    (by
      intro w hw
      by_cases hw_indep : w.Indep
      · right
        left
        exact ⟨hw_indep,
          planePairGraphEdge_of_genuineEndpointPlanePairGraphEdge_of_indep hp hw_indep hw.1,
          planePairGraphEdge_of_genuineEndpointPlanePairGraphEdge_of_indep hw_indep hq hw.2⟩
      · exact Or.inl hw_indep)
  have hnonindep := eventProb_affPlane_not_indep_le_inv_card (F := F)
  have hindep :=
    hT.eventProb_indep_commonNeighbor_planePairGraphEdge_le_alphaPlus
      hp hq hline hcharts hgraph_not
  have hfalse :
      eventProb (fun _w : AffPlane F 3 => False) = 0 := by
    simp
  have hdecomp' :
      eventProb (fun w : AffPlane F 3 =>
        genuineEndpointPlanePairGraphEdge T p w ∧
          genuineEndpointPlanePairGraphEdge T w q) ≤
          eventProb (fun w : AffPlane F 3 => ¬ w.Indep) +
            eventProb (fun w : AffPlane F 3 =>
              w.Indep ∧ planePairGraphEdge T p w ∧ planePairGraphEdge T w q) := by
    simpa [hfalse, add_assoc] using hdecomp
  have hsum :
      eventProb (fun w : AffPlane F 3 =>
        genuineEndpointPlanePairGraphEdge T p w ∧
          genuineEndpointPlanePairGraphEdge T w q) ≤
          1 / (Fintype.card F : ℝ) +
            ((r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) := by
    nlinarith
  have htarget :
      1 / (Fintype.card F : ℝ) +
          ((r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) =
        (r : ℝ) / (Fintype.card F : ℝ) + 2 / (Fintype.card F : ℝ) := by
    ring
  nlinarith

/--
Paper `S₂` fixed-point incidence count: a uniformly sampled genuine affine
plane in `F³` contains any fixed ambient point with probability at most
`1 / |F|`.
-/
theorem eventProb_RS97PlaneSet_chart_mem_le_inv_card (x : Fin 3 → F) :
    eventProb (fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3).mem x) ≤
      1 / (Fintype.card F : ℝ) := by
  have heq :
      eventProb (fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3).mem x) =
        eventProb (fun P : RS97PlaneSet F 3 => x ∈ P.1) := by
    congr 1
    funext P
    apply propext
    rw [← P.chart_points, AffPlane.mem_points]
  rw [heq]
  exact le_of_eq (RS97PlaneSet.eventProb_mem_dim3_eq_inv_card (F := F) x)

/--
Union-bound form of the fixed-point incidence count for a finite set of
parameters on an endpoint intersection line.
-/
theorem eventProb_RS97PlaneSet_chart_mem_finset_le_card_div
    (S : Finset F) (x : F → Fin 3 → F) :
    eventProb (fun W : RS97PlaneSet F 3 =>
      ∃ t ∈ S, (W.chart : AffPlane F 3).mem (x t)) ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have heq : (fun W : RS97PlaneSet F 3 => ∃ t ∈ S, (W.chart : AffPlane F 3).mem (x t)) =
      (fun W : RS97PlaneSet F 3 =>
        ∃ t : {t : F // t ∈ S}, (W.chart : AffPlane F 3).mem (x t.1)) := by
    funext W
    apply propext
    constructor
    · rintro ⟨t, htS, hmem⟩
      exact ⟨⟨t, htS⟩, hmem⟩
    · rintro ⟨t, hmem⟩
      exact ⟨t.1, t.2, hmem⟩
  rw [heq]
  calc
    eventProb (fun W : RS97PlaneSet F 3 =>
        ∃ t : {t : F // t ∈ S}, (W.chart : AffPlane F 3).mem (x t.1))
        ≤ ∑ t : {t : F // t ∈ S},
            eventProb (fun W : RS97PlaneSet F 3 =>
              (W.chart : AffPlane F 3).mem (x t.1)) :=
          Probability.eventProb_exists_le_sum (Ω := RS97PlaneSet F 3) (ι := {t : F // t ∈ S})
            (fun t (W : RS97PlaneSet F 3) => (W.chart : AffPlane F 3).mem (x t.1))
    _ ≤ ∑ _t : {t : F // t ∈ S}, (1 / (Fintype.card F : ℝ)) := by
      gcongr
      exact eventProb_RS97PlaneSet_chart_mem_le_inv_card _
    _ = (S.card : ℝ) / (Fintype.card F : ℝ) := by
      have hcard_sub : Fintype.card {t : F // t ∈ S} = S.card := by
        rw [Fintype.card_subtype]
        simp
      rw [Finset.sum_const, Finset.card_univ, hcard_sub]
      ring

theorem eventProb_RS97PlaneSet_planeMeetsTwoLineAgreeSet_le_card_div
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F)
    (p q : AffPlane F 3) (ℓp ℓq : AffLine F 2) :
    eventProb (fun W : RS97PlaneSet F 3 =>
      planeMeetsTwoLineAgreeSet T p q ℓp ℓq (W.chart : AffPlane F 3)) ≤
      ((twoLineAgreeSet (T p) (T q) ℓp ℓq).card : ℝ) / (Fintype.card F : ℝ) := by
  simpa [planeMeetsTwoLineAgreeSet] using
    eventProb_RS97PlaneSet_chart_mem_finset_le_card_div
      (F := F) (S := twoLineAgreeSet (T p) (T q) ℓp ℓq)
      (x := fun t => p.pointAt (ℓp.pointAt t))

/-- A genuine geometric plane in `F³` has exactly `|F|²` direction vectors. -/
theorem RS97PlaneSet.chart_dirSpan_filter_card_dim3 (P : RS97PlaneSet F 3) :
    ((Finset.univ : Finset (Fin 3 → F)).filter
      (fun v => v ∈ (P.chart : AffPlane F 3).dirSpan)).card =
      Fintype.card F ^ 2 := by
  classical
  let : Fintype ((P.chart : AffPlane F 3).dirSpan) := Fintype.ofFinite _
  have hcard :
      Fintype.card ((P.chart : AffPlane F 3).dirSpan) = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := ((P.chart : AffPlane F 3).dirSpan)),
      RS97Plane.dirSpan_finrank]
  rw [← Fintype.card_subtype
    (fun v : Fin 3 → F => v ∈ (P.chart : AffPlane F 3).dirSpan), hcard]

/-- Total incidences between genuine planes and ambient direction vectors. -/
theorem sum_RS97PlaneSet_dirSpanMultiplicities_eq :
    (∑ v : Fin 3 → F,
        ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
          (fun P => v ∈ (P.chart : AffPlane F 3).dirSpan)).card) =
      Fintype.card (RS97PlaneSet F 3) * Fintype.card F ^ 2 := by
  classical
  calc
    (∑ v : Fin 3 → F,
        ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
          (fun P => v ∈ (P.chart : AffPlane F 3).dirSpan)).card)
        = ∑ v : Fin 3 → F, ∑ P : RS97PlaneSet F 3,
            if v ∈ (P.chart : AffPlane F 3).dirSpan then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro v _hv
          rw [Finset.card_filter]
    _ = ∑ P : RS97PlaneSet F 3, ∑ v : Fin 3 → F,
          if v ∈ (P.chart : AffPlane F 3).dirSpan then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ P : RS97PlaneSet F 3, Fintype.card F ^ 2 := by
          apply Finset.sum_congr rfl
          intro P _hP
          rw [← Finset.card_filter,
            RS97PlaneSet.chart_dirSpan_filter_card_dim3 (F := F) P]
    _ = Fintype.card (RS97PlaneSet F 3) * Fintype.card F ^ 2 := by
          simp [Finset.sum_const]

/-- Nonzero direction fibers of the genuine `S₂` sampler all have the same cardinality. -/
theorem RS97PlaneSet.dirFiber_card_eq_of_ne {v w : Fin 3 → F}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
      (fun P => v ∈ (P.chart : AffPlane F 3).dirSpan)).card =
    ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
      (fun P => w ∈ (P.chart : AffPlane F 3).dirSpan)).card := by
  classical
  let Vv : Submodule F (Fin 3 → F) := Submodule.span F ({v} : Set (Fin 3 → F))
  let Vw : Submodule F (Fin 3 → F) := Submodule.span F ({w} : Set (Fin 3 → F))
  have hVv : Module.finrank F Vv = 1 := by
    change Module.finrank F (Submodule.span F ({v} : Set (Fin 3 → F))) = 1
    rw [finrank_span_singleton]
    simp [hv]
  have hVw : Module.finrank F Vw = 1 := by
    change Module.finrank F (Submodule.span F ({w} : Set (Fin 3 → F))) = 1
    rw [finrank_span_singleton]
    simp [hw]
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_map_eq_of_finrank_eq (K := F) Vv Vw
    (hVv.trans hVw.symm)
  apply Finset.card_equiv (RS97PlaneSet.mapLinearEquivEquiv (F := F) φ)
  intro P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change v ∈ (P.chart : AffPlane F 3).dirSpan ↔
    w ∈ ((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3).dirSpan
  rw [RS97PlaneSet.chart_dirSpan_mapLinearEquiv]
  exact (mem_map_submodule_iff_of_map_span_singleton_eq
    (K := F) (φ := φ) (S := (P.chart : AffPlane F 3).dirSpan)
    (v := v) (w := w) (by simpa [Vv, Vw] using hφ)).symm

/-- Direction-vector form of the genuine `S₂` fixed-direction incidence count. -/
theorem eventProb_RS97PlaneSet_dir_mem_dirSpan_le_inv_card {v : Fin 3 → F}
    (hv : v ≠ 0) :
    eventProb (fun W : RS97PlaneSet F 3 => v ∈ (W.chart : AffPlane F 3).dirSpan) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  let c := ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
    (fun P => v ∈ (P.chart : AffPlane F 3).dirSpan)).card
  let N := Fintype.card (RS97PlaneSet F 3)
  let q := Fintype.card F
  let Q := Fintype.card (Fin 3 → F)
  have hfiber :
      ∀ w : Fin 3 → F, w ≠ 0 →
        ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
          (fun P => w ∈ (P.chart : AffPlane F 3).dirSpan)).card = c := by
    intro w hw
    simpa [c] using RS97PlaneSet.dirFiber_card_eq_of_ne (F := F) hw hv
  have hzero :
      ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
        (fun P => (0 : Fin 3 → F) ∈ (P.chart : AffPlane F 3).dirSpan)).card = N := by
    simp [N]
  have hnonzero_sum :
      (∑ w ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0,
          ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
            (fun P => w ∈ (P.chart : AffPlane F 3).dirSpan)).card) =
        ((Finset.univ : Finset (Fin 3 → F)).erase 0).card * c := by
    calc
      (∑ w ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0,
          ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
            (fun P => w ∈ (P.chart : AffPlane F 3).dirSpan)).card)
          = ∑ _w ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0, c := by
            apply Finset.sum_congr rfl
            intro w hw
            exact hfiber w (by
              have hw' := (Finset.mem_erase.mp hw).1
              simpa [eq_comm] using hw')
      _ = ((Finset.univ : Finset (Fin 3 → F)).erase 0).card * c := by
            simp [Finset.sum_const]
  have hsplit :
      (∑ w : Fin 3 → F,
          ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
            (fun P => w ∈ (P.chart : AffPlane F 3).dirSpan)).card) =
        N + (Q - 1) * c := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 3 → F))
      (fun w =>
        ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
          (fun P => w ∈ (P.chart : AffPlane F 3).dirSpan)).card)
      (Finset.mem_univ 0)]
    rw [hzero, hnonzero_sum]
    have herase :
        ((Finset.univ : Finset (Fin 3 → F)).erase 0).card = Q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0)]
      simp [Q]
    rw [herase]
  have hsum := sum_RS97PlaneSet_dirSpanMultiplicities_eq (F := F)
  have hcount_nat : (Q - 1) * c = N * (q ^ 2 - 1) := by
    have hsum' : N + (Q - 1) * c = N * q ^ 2 := by
      rw [← hsplit, hsum]
    have hq2_one : 1 ≤ q ^ 2 := by
      have hq_pos_local : 0 < q := Fintype.card_pos_iff.mpr inferInstance
      nlinarith
    have hmul_pred : N * (q ^ 2 - 1) + N = N * q ^ 2 := by
      rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel]
      simpa using Nat.mul_le_mul_left N hq2_one
    omega
  have hQ : Q = q ^ 3 := by
    simp [Q, q]
  have hq_pos_nat : 0 < q := by exact Fintype.card_pos_iff.mpr inferInstance
  have hN_pos_nat : 0 < N := by exact Fintype.card_pos_iff.mpr inferInstance
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hcount_real :
      ((q ^ 3 - 1 : ℕ) : ℝ) * (c : ℝ) =
        (N : ℝ) * ((q ^ 2 - 1 : ℕ) : ℝ) := by
    have := hcount_nat
    rw [hQ] at this
    exact_mod_cast this
  have hlinear_le : (c : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
    have hq_ge_two_nat : 2 ≤ q := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
    have hden_pos : (0 : ℝ) < ((q ^ 3 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by
        have : 1 < q ^ 3 := by nlinarith [hq_ge_two_nat]
        omega)
    have hfactor :
        ((q ^ 2 - 1 : ℕ) : ℝ) * (q : ℝ) ≤ ((q ^ 3 - 1 : ℕ) : ℝ) := by
      have hq_ge_one_nat : 1 ≤ q := hq_ge_two_nat.trans' (by norm_num)
      have hq2_one : 1 ≤ q ^ 2 := by nlinarith [hq_ge_two_nat]
      have hq3_one : 1 ≤ q ^ 3 := by nlinarith [hq_ge_two_nat]
      have hfactor_int :
          (((q ^ 2 - 1) * q : ℕ) : ℤ) ≤ ((q ^ 3 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hq2_one, Nat.cast_sub hq3_one]
        push_cast
        ring_nf
        have hq_ge_one_int : (1 : ℤ) ≤ q := by exact_mod_cast hq_ge_one_nat
        linarith
      exact_mod_cast hfactor_int
    nlinarith [hcount_real, hfactor, hden_pos, hN_pos]
  have hprob :
      eventProb (fun W : RS97PlaneSet F 3 => v ∈ (W.chart : AffPlane F 3).dirSpan) =
        (c : ℝ) / (N : ℝ) := by
    unfold eventProb Probability.avg
    have h_eq :
        (fun P : RS97PlaneSet F 3 =>
          @ite ℝ (v ∈ (P.chart : AffPlane F 3).dirSpan)
            (Classical.propDecidable (v ∈ (P.chart : AffPlane F 3).dirSpan)) 1 0) =
          (fun P : RS97PlaneSet F 3 =>
            @ite ℝ (v ∈ (P.chart : AffPlane F 3).dirSpan) (inferInstance) 1 0) := by
      funext P
      congr 1
    rw [h_eq, Finset.sum_boole]
  rw [hprob]
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  field_simp [hN_ne, hq_ne]
  exact hlinear_le

/--
Paper `S₂` fixed-direction incidence count: a uniformly sampled genuine affine
plane in `F³` has direction span containing a fixed nonzero line direction with
probability at most `1 / |F|`.

-/
theorem eventProb_RS97PlaneSet_line_dir_mem_dirSpan_le_inv_card (ℓ : AffLine F 3)
    (hℓ : ℓ.Nondegenerate) :
    eventProb (fun W : RS97PlaneSet F 3 => ℓ.dir ∈ (W.chart : AffPlane F 3).dirSpan) ≤
      1 / (Fintype.card F : ℝ) := by
  exact eventProb_RS97PlaneSet_dir_mem_dirSpan_le_inv_card (F := F)
    (AffLine.dir_ne_zero_of_nondegenerate hℓ)

/--
Paper `S₂` bad-geometry count used in Claim 3.  Once endpoint charts are
aligned to the common line, bad geometry for a genuine third plane implies that
the third plane's direction contains the endpoint line direction.
-/
theorem eventProb_RS97PlaneSet_badGeometry_le_inv_card
    {P Q : RS97PlaneSet F 3} {ℓ : AffLine F 3} {ℓP ℓQ : AffLine F 2}
    (hcharts : IntersectionLineCharts (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3)
      ℓP ℓQ)
    (hline : (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3) ℓ) :
    eventProb (fun W : RS97PlaneSet F 3 =>
      planePairGraphBadGeometry (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP
        (W.chart : AffPlane F 3)) ≤
      1 / (Fintype.card F : ℝ) := by
  refine (Probability.eventProb_mono ?_).trans
    (eventProb_RS97PlaneSet_line_dir_mem_dirSpan_le_inv_card (F := F) ℓ hline.1)
  intro W hbad
  exact planePairGraphBadGeometry_indep_imp_line_dir_mem_dirSpan
    hcharts hline P.chart.property Q.chart.property W.chart.property hbad

/--
Paper-compatible Claim 3 incidence input: for endpoint planes in the genuine
plane set `S₂`, choose aligned chart lines in the two endpoint coordinates, and
the residual bad-geometry event over the genuine `S₂` third-plane sampler has
probability at most `1 / |F|`.
-/
theorem exists_intersectionLineCharts_rs97PlaneSet_badGeometry_le_inv_card
    {P Q : RS97PlaneSet F 3} {ℓ : AffLine F 3}
    (hline : (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3) ℓ) :
    ∃ ℓP ℓQ : AffLine F 2,
      IntersectionLineCharts (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP ℓQ ∧
        eventProb (fun W : RS97PlaneSet F 3 =>
          planePairGraphBadGeometry
            (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP
            (W.chart : AffPlane F 3)) ≤
          1 / (Fintype.card F : ℝ) := by
  obtain ⟨ℓP, ℓQ, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep
      P.chart.property Q.chart.property hline
  exact ⟨ℓP, ℓQ, hcharts,
    eventProb_RS97PlaneSet_badGeometry_le_inv_card hcharts hline⟩

/--
Claim 3 cover event: a common neighbour either meets the endpoint line in the
small agreement set, or misses that endpoint line entirely.
-/
theorem common_neighbor_imp_meetsAgree_or_missesIntersectionChart {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q w : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq)
    (hpw : planePairAccepts T (p, w)) (hwq : planePairAccepts T (w, q)) :
    planeMeetsTwoLineAgreeSet T p q ℓp ℓq w ∨
      ¬ planeMeetsIntersectionChart p ℓp w := by
  by_cases hmeet : planeMeetsIntersectionChart p ℓp w
  · exact Or.inl (planeMeetsTwoLineAgreeSet_of_meetsIntersectionChart_of_not_disagree
      hmeet (not_planeMeetsTwoLineDisagreeSet_of_common_neighbor hcharts hpw hwq))
  · exact Or.inr hmeet

/--
Probability form of the Claim 3 cover: common-neighbour probability is bounded
by the probability of meeting the small agreement set plus the probability of
missing the endpoint line.
-/
theorem commonNeighborProb_planePairAccepts_le_meetsAgree_add_missIntersectionChart
    {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    {p q : AffPlane F d} {ℓp ℓq : AffLine F 2}
    (hcharts : IntersectionLineCharts p q ℓp ℓq) :
    commonNeighborProb (fun u v : AffPlane F d => planePairAccepts T (u, v)) p q ≤
      eventProb (fun w : AffPlane F d => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w) +
        eventProb (fun w : AffPlane F d => ¬ planeMeetsIntersectionChart p ℓp w) := by
  rw [commonNeighborProb_eq_eventProb]
  have hcover : ∀ w : AffPlane F d,
      (planePairAccepts T (p, w) ∧ planePairAccepts T (w, q)) →
      planeMeetsTwoLineAgreeSet T p q ℓp ℓq w ∨
        ¬ planeMeetsIntersectionChart p ℓp w ∨ False := by
    intro w hw
    rcases common_neighbor_imp_meetsAgree_or_missesIntersectionChart hcharts hw.1 hw.2 with
      hagree | hmiss
    · exact Or.inl hagree
    · exact Or.inr (Or.inl hmiss)
  have hunion := Probability.eventProb_union3_le
    (Ω := AffPlane F d)
    (Bad := fun w : AffPlane F d => planePairAccepts T (p, w) ∧ planePairAccepts T (w, q))
    (A := fun w : AffPlane F d => planeMeetsTwoLineAgreeSet T p q ℓp ℓq w)
    (B := fun w : AffPlane F d => ¬ planeMeetsIntersectionChart p ℓp w)
    (C := fun _w : AffPlane F d => False)
    hcover
  rw [Probability.eventProb_false] at hunion
  linarith

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.lineIntersection_symm {d : ℕ}
    {p q : AffPlane F d} {ℓ : AffLine F d}
    (h : p.lineIntersection q ℓ) :
    q.lineIntersection p ℓ := by
  refine ⟨h.1, ?_⟩
  intro x
  constructor
  · intro hx
    exact ((h.2 x).mp hx).symm
  · intro hx
    exact (h.2 x).mpr hx.symm

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.intersectByLine_symm {d : ℕ}
    {p q : AffPlane F d} (h : p.intersectByLine q) :
    q.intersectByLine p := by
  rcases h with ⟨ℓ, hℓ⟩
  exact ⟨ℓ, AffPlane.lineIntersection_symm hℓ⟩

omit [Fintype F] [DecidableEq F] in
theorem planesAgreeOnInter_symm {d : ℕ}
    {Tp Tq : MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (h : planesAgreeOnInter Tp Tq p q) :
    planesAgreeOnInter Tq Tp q p := by
  intro x su st hsu hst
  exact (h x st su hst hsu).symm

omit [Fintype F] [DecidableEq F] in
/-- Disjoint plane images agree on their intersection vacuously. -/
theorem planesAgreeOnInter_of_disjoint {d : ℕ}
    {Tp Tq : MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (hdisj : ∀ x : Fin d → F, p.mem x → q.mem x → False) :
    planesAgreeOnInter Tp Tq p q := by
  intro x st su hst hsu
  exact False.elim (hdisj x ⟨st, hst⟩ ⟨su, hsu⟩)

omit [Fintype F] [DecidableEq F] in
/--
In `F^3`, two genuine planes with different direction spans that do not
intersect in a line have no common point.
-/
theorem AffPlane.disjoint_of_not_intersectByLine_of_indep_of_dirSpan_ne
    {p q : AffPlane F 3} (hp : p.Indep) (hq : q.Indep)
    (hspan : p.dirSpan ≠ q.dirSpan) (hnot : ¬ p.intersectByLine q) :
    ∀ x : Fin 3 → F, p.mem x → q.mem x → False := by
  intro x hpx hqx
  exact hnot (exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne
    hp hq hpx hqx hspan)

omit [Fintype F] [DecidableEq F] in
/--
Default graph edges between parallel genuine `F^3` planes carry no
intersection-agreement obligation.
-/
theorem planesAgreeOnInter_of_not_intersectByLine_of_indep_of_dirSpan_ne
    {Tp Tq : MvPolynomial (Fin 2) F} {p q : AffPlane F 3}
    (hp : p.Indep) (hq : q.Indep)
    (hspan : p.dirSpan ≠ q.dirSpan) (hnot : ¬ p.intersectByLine q) :
    planesAgreeOnInter Tp Tq p q :=
  planesAgreeOnInter_of_disjoint
    (AffPlane.disjoint_of_not_intersectByLine_of_indep_of_dirSpan_ne hp hq hspan hnot)

omit [Fintype F] [DecidableEq F] in
theorem planePairAccepts_symm {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (h : planePairAccepts T (p, q)) :
    planePairAccepts T (q, p) := by
  rcases h with ⟨ℓ, hline, hagree⟩
  exact ⟨ℓ, AffPlane.lineIntersection_symm hline, planesAgreeOnInter_symm hagree⟩

omit [Fintype F] [DecidableEq F] in
theorem planePairGraphEdge_symm {d : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (h : planePairGraphEdge T p q) :
    planePairGraphEdge T q p := by
  rcases h with hEq | hDefault | hAccept
  · exact Or.inl hEq.symm
  · exact Or.inr (Or.inl (fun hInter => hDefault (AffPlane.intersectByLine_symm hInter)))
  · exact Or.inr (Or.inr (planePairAccepts_symm hAccept))

omit [Fintype F] [DecidableEq F] in
/--
Graph edges between genuine `F³` endpoint planes imply faithful agreement on
the common point set, provided equal geometric planes have not been represented
by distinct parallel charts.  Accepting sampled pairs agree by definition, exact
loops agree by coordinate injectivity, and parallel distinct-direction pairs are
disjoint.
-/
theorem planesAgreeOnInter_of_planePairGraphEdge_of_indep_of_eq_or_dirSpan_ne
    {T : AffPlane F 3 → MvPolynomial (Fin 2) F} {p q : AffPlane F 3}
    (hp : p.Indep) (hq : q.Indep)
    (hshape : p = q ∨ p.dirSpan ≠ q.dirSpan)
    (hedge : planePairGraphEdge T p q) :
    planesAgreeOnInter (T p) (T q) p q := by
  rcases hshape with rfl | hspan
  · exact planesAgreeOnInter_self_of_indep (T p) p hp
  · rcases hedge with hpq | hnot | haccept
    · exact False.elim (hspan (by rw [hpq]))
    · exact planesAgreeOnInter_of_not_intersectByLine_of_indep_of_dirSpan_ne
        hp hq hspan hnot
    · rcases haccept with ⟨_ℓ, _hline, hagree⟩
      exact hagree

omit [Fintype F] [DecidableEq F] in
/--
Clique-level form of
`planesAgreeOnInter_of_planePairGraphEdge_of_indep_of_eq_or_dirSpan_ne`.
It converts a raw consistency-graph clique into the pairwise-intersection
agreement hypothesis of Lemma 4 once the clique has genuine charts and
no duplicate chart presentations of the same direction span.
-/
theorem pairwisePlanesAgreeOnInter_of_graphClique_indep_of_eq_or_dirSpan_ne
    (Y : Finset (AffPlane F 3)) {T : AffPlane F 3 → MvPolynomial (Fin 2) F}
    (hindep : ∀ p ∈ Y, p.Indep)
    (hshape : ∀ p ∈ Y, ∀ q ∈ Y, p = q ∨ p.dirSpan ≠ q.dirSpan)
    (hclique : ∀ p ∈ Y, ∀ q ∈ Y, planePairGraphEdge T p q) :
    ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q := by
  intro p hp q hq
  exact planesAgreeOnInter_of_planePairGraphEdge_of_indep_of_eq_or_dirSpan_ne
    (hindep p hp) (hindep q hq) (hshape p hp q hq) (hclique p hp q hq)

/-- Plane-pair acceptance over the paper's genuine plane set `S₂`. -/
def rs97PlanePairAccepts {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F)
    (pq : RS97Plane F d × RS97Plane F d) : Prop :=
  ∃ ℓ : AffLine F d,
    (pq.1 : AffPlane F d).lineIntersection (pq.2 : AffPlane F d) ℓ ∧
      planesAgreeOnInter (T pq.1) (T pq.2)
        (pq.1 : AffPlane F d) (pq.2 : AffPlane F d)

/-- Acceptance probability of the plane-pair test over genuine paper planes. -/
def rs97PlanePairAcceptProb {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) : ℝ :=
  conditionalEventProb
    (fun pq : RS97Plane F d × RS97Plane F d =>
      (pq.1 : AffPlane F d).intersectByLine (pq.2 : AffPlane F d))
    (rs97PlanePairAccepts T)

/--
The concrete consistency graph over genuine paper planes.  Non-sampled pairs are
edges by default; sampled pairs are edges exactly when the plane-pair test
accepts.
-/
def rs97PlaneGraphEdge {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F)
    (p q : RS97Plane F d) : Prop :=
  p = q ∨ ¬ (p : AffPlane F d).intersectByLine (q : AffPlane F d) ∨
    rs97PlanePairAccepts T (p, q)

omit [Fintype F] [DecidableEq F] in
theorem rs97PlanePairAccepts_symm {d : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {p q : RS97Plane F d}
    (h : rs97PlanePairAccepts T (p, q)) :
    rs97PlanePairAccepts T (q, p) := by
  rcases h with ⟨ℓ, hline, hagree⟩
  exact ⟨ℓ, AffPlane.lineIntersection_symm hline, planesAgreeOnInter_symm hagree⟩

omit [Fintype F] [DecidableEq F] in
theorem rs97PlaneGraphEdge_symm {d : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {p q : RS97Plane F d}
    (h : rs97PlaneGraphEdge T p q) :
    rs97PlaneGraphEdge T q p := by
  rcases h with hpq | hdefault | haccept
  · exact Or.inl hpq.symm
  · exact Or.inr (Or.inl (fun hInter => hdefault (AffPlane.intersectByLine_symm hInter)))
  · exact Or.inr (Or.inr (rs97PlanePairAccepts_symm haccept))

omit [Fintype F] [DecidableEq F] in
theorem planePairAccepts_rs97PlaneTableAsRaw_of_rs97PlanePairAccepts {d : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {p q : RS97Plane F d}
    (h : rs97PlanePairAccepts T (p, q)) :
    planePairAccepts (rs97PlaneTableAsRaw T) ((p : AffPlane F d), (q : AffPlane F d)) := by
  rcases h with ⟨ℓ, hline, hagree⟩
  refine ⟨ℓ, hline, ?_⟩
  simpa [rs97PlaneTableAsRaw_apply] using hagree

omit [Fintype F] [DecidableEq F] in
theorem rs97PlanePairAccepts_of_planePairAccepts_rs97PlaneTableAsRaw {d : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {p q : RS97Plane F d}
    (h : planePairAccepts (rs97PlaneTableAsRaw T)
      ((p : AffPlane F d), (q : AffPlane F d))) :
    rs97PlanePairAccepts T (p, q) := by
  rcases h with ⟨ℓ, hline, hagree⟩
  refine ⟨ℓ, hline, ?_⟩
  simpa [rs97PlaneTableAsRaw_apply] using hagree

omit [Fintype F] [DecidableEq F] in
theorem planePairGraphEdge_rs97PlaneTableAsRaw_of_rs97PlaneGraphEdge {d : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {p q : RS97Plane F d}
    (h : rs97PlaneGraphEdge T p q) :
    planePairGraphEdge (rs97PlaneTableAsRaw T)
      (p : AffPlane F d) (q : AffPlane F d) := by
  rcases h with hpq | hdefault | haccept
  · exact Or.inl (congrArg Subtype.val hpq)
  · exact Or.inr (Or.inl hdefault)
  · exact Or.inr (Or.inr (planePairAccepts_rs97PlaneTableAsRaw_of_rs97PlanePairAccepts haccept))

omit [Fintype F] [DecidableEq F] in
theorem rs97PlaneGraphEdge_of_planePairGraphEdge_rs97PlaneTableAsRaw {d : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {p q : RS97Plane F d}
    (h : planePairGraphEdge (rs97PlaneTableAsRaw T)
      (p : AffPlane F d) (q : AffPlane F d)) :
    rs97PlaneGraphEdge T p q := by
  rcases h with hpq | hdefault | haccept
  · exact Or.inl (Subtype.ext hpq)
  · exact Or.inr (Or.inl hdefault)
  · exact Or.inr (Or.inr (rs97PlanePairAccepts_of_planePairAccepts_rs97PlaneTableAsRaw haccept))

/--
Claim 3 for the genuine independent-chart graph, with the explicit factor paid
for conditioning raw affine-plane charts on independence.  The version over the
geometric plane set `S₂` without this factor is `rs97_claim3_planeSet`; this version
removes degenerate endpoints and third-plane charts from the graph argument
without adding a hypothesis.
-/
theorem RS97PlaneTableDegreeLE.betaBound_rs97PlaneGraphEdge_le_two_mul
    {T : RS97Plane F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneTableDegreeLE T r) :
    BetaBoundLe (rs97PlaneGraphEdge T)
      (2 * ((r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ))) := by
  classical
  intro p q hnot
  let Traw : AffPlane F 3 → MvPolynomial (Fin 2) F := rs97PlaneTableAsRaw T
  have hrawDeg : PlaneTableDegreeLE Traw r :=
    RS97PlaneTableDegreeLE.asRaw hTdeg
  have hrawNot : ¬ planePairGraphEdge Traw (p : AffPlane F 3) (q : AffPlane F 3) := by
    intro hraw
    exact hnot (rs97PlaneGraphEdge_of_planePairGraphEdge_rs97PlaneTableAsRaw hraw)
  obtain ⟨_hpq, hinter, _hreject⟩ := not_planePairGraphEdge_iff.mp hrawNot
  obtain ⟨ℓ, hline⟩ := hinter
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep
      p.property q.property hline
  rw [commonNeighborProb_eq_eventProb]
  change eventProb (fun w : {w : AffPlane F 3 // w.Indep} =>
      rs97PlaneGraphEdge T p ⟨w.1, w.2⟩ ∧
        rs97PlaneGraphEdge T ⟨w.1, w.2⟩ q) ≤
    2 * ((r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ))
  have hmono :
      eventProb (fun w : {w : AffPlane F 3 // w.Indep} =>
          rs97PlaneGraphEdge T p ⟨w.1, w.2⟩ ∧
            rs97PlaneGraphEdge T ⟨w.1, w.2⟩ q) ≤
        eventProb (fun w : {w : AffPlane F 3 // w.Indep} =>
          planePairGraphEdge Traw (p : AffPlane F 3) w.1 ∧
            planePairGraphEdge Traw w.1 (q : AffPlane F 3)) := by
    refine Probability.eventProb_mono ?_
    intro w hw
    exact ⟨
      planePairGraphEdge_rs97PlaneTableAsRaw_of_rs97PlaneGraphEdge hw.1,
      planePairGraphEdge_rs97PlaneTableAsRaw_of_rs97PlaneGraphEdge hw.2⟩
  have hEq := eventProb_subtype_eq_conditionalEventProb
    (space := fun w : AffPlane F 3 => w.Indep)
    (event := fun w : AffPlane F 3 =>
      planePairGraphEdge Traw (p : AffPlane F 3) w ∧
        planePairGraphEdge Traw w (q : AffPlane F 3))
  have hrawBound :=
    hrawDeg.conditionalEventProb_indep_commonNeighbor_planePairGraphEdge_le_two_mul
      (p := (p : AffPlane F 3)) (q := (q : AffPlane F 3))
      p.property q.property hline hcharts hrawNot
  exact hmono.trans (hEq.trans_le hrawBound)

/-- Tagged table value for the genuine-plane consistency graph. -/
abbrev RS97PlaneTaggedPoly (F : Type*) [Field F] (d : ℕ) :=
  RS97Plane F d × MvPolynomial (Fin 2) F

/-- A genuine-plane table as a tagged table for the abstract graph API. -/
def rs97PlaneTaggedTable {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) :
    ConsistencyTable (RS97Plane F d) (RS97PlaneTaggedPoly F d) :=
  fun p => (p, T p)

/-- Agreement predicate for tagged genuine-plane table entries. -/
def rs97PlaneTaggedAgreeLine {d : ℕ} :
    AgreeOnLine (AffLine F d) (RS97PlaneTaggedPoly F d) :=
  fun _ P Q => planesAgreeOnInter P.2 Q.2
    (P.1 : AffPlane F d) (Q.1 : AffPlane F d)

/-- The incidence structure on genuine paper planes, viewed through their charts. -/
def rs97PlaneIncidenceStructure {d : ℕ} :
    IncidenceStructure (AffLine F d) (RS97Plane F d) where
  LineInPlane := fun _ _ => False
  Intersect := fun p q ℓ =>
    (p : AffPlane F d).lineIntersection (q : AffPlane F d) ℓ
  Parallel := fun p q =>
    ¬ (p : AffPlane F d).intersectByLine (q : AffPlane F d)
  parallel_symm := by
    intro p q hp hq
    exact hp (AffPlane.intersectByLine_symm hq)
  intersect_symm := by
    intro p q ℓ hℓ
    exact AffPlane.lineIntersection_symm hℓ
  intersect_of_common := by
    intro _ _ _ _ hline _
    exact False.elim hline
  intersect_or_parallel := by
    intro p q _
    by_cases h : (p : AffPlane F d).intersectByLine (q : AffPlane F d)
    · exact Or.inl h
    · exact Or.inr h

omit [Fintype F] [DecidableEq F] in
theorem rs97PlaneTaggedAgreeLine_symm {d : ℕ} :
    ∀ ℓ (P Q : RS97PlaneTaggedPoly F d),
      rs97PlaneTaggedAgreeLine (F := F) ℓ P Q →
      rs97PlaneTaggedAgreeLine (F := F) ℓ Q P := by
  intro _ P Q h
  exact planesAgreeOnInter_symm h

omit [Fintype F] [DecidableEq F] in
theorem rs97PlaneTagged_consistencyGraph_iff_rs97PlaneGraphEdge {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) (p q : RS97Plane F d) :
    consistencyGraph (rs97PlaneIncidenceStructure (F := F) (d := d))
      (rs97PlaneTaggedAgreeLine (F := F) (d := d)) (rs97PlaneTaggedTable T) p q ↔
      rs97PlaneGraphEdge T p q := by
  rfl

omit [Fintype F] [DecidableEq F] in
theorem rs97PlaneTagged_consistencyGraph_eq_rs97PlaneGraphEdge {d : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) :
    consistencyGraph (rs97PlaneIncidenceStructure (F := F) (d := d))
      (rs97PlaneTaggedAgreeLine (F := F) (d := d)) (rs97PlaneTaggedTable T) =
      rs97PlaneGraphEdge T := by
  funext p q
  exact propext (rs97PlaneTagged_consistencyGraph_iff_rs97PlaneGraphEdge T p q)

omit [DecidableEq F] in
/--
The genuine-plane consistency graph has default edges outside the sampled
line-intersection space, so its edge density lower-bounds the conditional
plane-vs-plane acceptance probability over `S₂`.
-/
theorem rs97PlanePairAcceptProb_le_edgeProb_rs97PlaneGraphEdge
    (T : RS97Plane F 3 → MvPolynomial (Fin 2) F) :
    rs97PlanePairAcceptProb T ≤ edgeProb (rs97PlaneGraphEdge T) := by
  unfold rs97PlanePairAcceptProb
  have hcond :=
    conditionalEventProb_le_eventProb_not_space_or_event
      (space := fun pq : RS97Plane F 3 × RS97Plane F 3 =>
        (pq.1 : AffPlane F 3).intersectByLine (pq.2 : AffPlane F 3))
      (event := rs97PlanePairAccepts T)
  refine hcond.trans ?_
  rw [edgeProb_eq_eventProb]
  refine Probability.eventProb_mono ?_
  intro pq hpq
  rcases hpq with hnot | haccept
  · exact Or.inr (Or.inl hnot)
  · exact Or.inr (Or.inr haccept)

omit [DecidableEq F] in
theorem isPairwiseConsistentAtLeast_rs97PlaneTagged_of_rs97PlanePairAcceptProb
    (T : RS97Plane F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hpw : gamma ≤ rs97PlanePairAcceptProb T) :
    IsPairwiseConsistentAtLeast
      (rs97PlaneIncidenceStructure (F := F) (d := 3))
      (rs97PlaneTaggedAgreeLine (F := F) (d := 3)) (rs97PlaneTaggedTable T) gamma := by
  unfold IsPairwiseConsistentAtLeast
  rw [rs97PlaneTagged_consistencyGraph_eq_rs97PlaneGraphEdge]
  exact hpw.trans (rs97PlanePairAcceptProb_le_edgeProb_rs97PlaneGraphEdge T)

omit [Fintype F] [DecidableEq F] in
theorem planesAgreeOnInter_of_rs97PlaneGraphEdge_of_eq_or_dirSpan_ne
    {T : RS97Plane F 3 → MvPolynomial (Fin 2) F} {p q : RS97Plane F 3}
    (hshape : p = q ∨ (p : AffPlane F 3).dirSpan ≠ (q : AffPlane F 3).dirSpan)
    (hedge : rs97PlaneGraphEdge T p q) :
    planesAgreeOnInter (T p) (T q) (p : AffPlane F 3) (q : AffPlane F 3) := by
  rcases hshape with rfl | hspan
  · exact planesAgreeOnInter_self_of_indep (T p) (p : AffPlane F 3) p.property
  · rcases hedge with hpq | hdefault | haccept
    · exact False.elim (hspan (by rw [hpq]))
    · exact planesAgreeOnInter_of_not_intersectByLine_of_indep_of_dirSpan_ne
        p.property q.property hspan hdefault
    · rcases haccept with ⟨_ℓ, _hline, hagree⟩
      exact hagree

omit [Fintype F] [DecidableEq F] in
theorem pairwisePlanesAgreeOnInter_of_rs97PlaneGraphClique_of_eq_or_dirSpan_ne
    (Y : Finset (RS97Plane F 3)) {T : RS97Plane F 3 → MvPolynomial (Fin 2) F}
    (hshape : ∀ p ∈ Y, ∀ q ∈ Y,
      p = q ∨ (p : AffPlane F 3).dirSpan ≠ (q : AffPlane F 3).dirSpan)
    (hclique : ∀ p ∈ Y, ∀ q ∈ Y, rs97PlaneGraphEdge T p q) :
    ∀ p ∈ Y, ∀ q ∈ Y,
      planesAgreeOnInter (T p) (T q) (p : AffPlane F 3) (q : AffPlane F 3) := by
  intro p hp q hq
  exact planesAgreeOnInter_of_rs97PlaneGraphEdge_of_eq_or_dirSpan_ne
    (hshape p hp q hq) (hclique p hp q hq)

/-- Plane-pair acceptance over geometric paper planes, using their chosen charts. -/
def rs97PlaneSetPairAccepts {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (pq : RS97PlaneSet F d × RS97PlaneSet F d) : Prop :=
  ∃ ℓ : AffLine F d,
    (pq.1.chart : AffPlane F d).lineIntersection (pq.2.chart : AffPlane F d) ℓ ∧
      planesAgreeOnInter (T pq.1) (T pq.2)
        (pq.1.chart : AffPlane F d) (pq.2.chart : AffPlane F d)

/-- Acceptance probability of the plane-pair test over geometric paper planes. -/
def rs97PlaneSetPairAcceptProb {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) : ℝ :=
  conditionalEventProb
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (rs97PlaneSetPairAccepts T)

/--
The concrete consistency graph over geometric paper planes.  Non-sampled pairs
are edges by default; sampled pairs are edges exactly when the plane-pair test
accepts.
-/
def rs97PlaneSetGraphEdge {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (P Q : RS97PlaneSet F d) : Prop :=
  P = Q ∨ ¬ (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d) ∨
    rs97PlaneSetPairAccepts T (P, Q)

theorem rs97PlaneSetPairAccepts_symm {d : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {P Q : RS97PlaneSet F d}
    (h : rs97PlaneSetPairAccepts T (P, Q)) :
    rs97PlaneSetPairAccepts T (Q, P) := by
  rcases h with ⟨ℓ, hline, hagree⟩
  exact ⟨ℓ, AffPlane.lineIntersection_symm hline, planesAgreeOnInter_symm hagree⟩

theorem rs97PlaneSetGraphEdge_symm {d : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {P Q : RS97PlaneSet F d}
    (h : rs97PlaneSetGraphEdge T P Q) :
    rs97PlaneSetGraphEdge T Q P := by
  rcases h with hpq | hdefault | haccept
  · exact Or.inl hpq.symm
  · exact Or.inr (Or.inl (fun hInter => hdefault (AffPlane.intersectByLine_symm hInter)))
  · exact Or.inr (Or.inr (rs97PlaneSetPairAccepts_symm haccept))

theorem planePairAccepts_rs97PlaneSetTableAsRaw_of_rs97PlaneSetPairAccepts {d : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {P Q : RS97PlaneSet F d}
    (h : rs97PlaneSetPairAccepts T (P, Q)) :
    planePairAccepts (rs97PlaneSetTableAsRaw T)
      ((P.chart : AffPlane F d), (Q.chart : AffPlane F d)) := by
  rcases h with ⟨ℓ, hline, hagree⟩
  refine ⟨ℓ, hline, ?_⟩
  simpa [rs97PlaneSetTableAsRaw_apply] using hagree

theorem rs97PlaneSetPairAccepts_of_planePairAccepts_rs97PlaneSetTableAsRaw {d : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {P Q : RS97PlaneSet F d}
    (h : planePairAccepts (rs97PlaneSetTableAsRaw T)
      ((P.chart : AffPlane F d), (Q.chart : AffPlane F d))) :
    rs97PlaneSetPairAccepts T (P, Q) := by
  rcases h with ⟨ℓ, hline, hagree⟩
  refine ⟨ℓ, hline, ?_⟩
  simpa [rs97PlaneSetTableAsRaw_apply] using hagree

theorem planePairGraphEdge_rs97PlaneSetTableAsRaw_of_rs97PlaneSetGraphEdge {d : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {P Q : RS97PlaneSet F d}
    (h : rs97PlaneSetGraphEdge T P Q) :
    planePairGraphEdge (rs97PlaneSetTableAsRaw T)
      (P.chart : AffPlane F d) (Q.chart : AffPlane F d) := by
  rcases h with hPQ | hdefault | haccept
  · subst Q
    exact Or.inl rfl
  · exact Or.inr (Or.inl hdefault)
  · exact Or.inr (Or.inr
      (planePairAccepts_rs97PlaneSetTableAsRaw_of_rs97PlaneSetPairAccepts haccept))

theorem rs97PlaneSetGraphEdge_of_planePairGraphEdge_rs97PlaneSetTableAsRaw {d : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {P Q : RS97PlaneSet F d}
    (h : planePairGraphEdge (rs97PlaneSetTableAsRaw T)
      (P.chart : AffPlane F d) (Q.chart : AffPlane F d)) :
    rs97PlaneSetGraphEdge T P Q := by
  rcases h with hchart | hdefault | haccept
  · exact Or.inl (RS97PlaneSet.chart_injective hchart)
  · exact Or.inr (Or.inl hdefault)
  · exact Or.inr (Or.inr
      (rs97PlaneSetPairAccepts_of_planePairAccepts_rs97PlaneSetTableAsRaw haccept))

/-- Tagged table value for the geometric-plane consistency graph. -/
abbrev RS97PlaneSetTaggedPoly (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :=
  RS97PlaneSet F d × MvPolynomial (Fin 2) F

/-- A geometric-plane table as a tagged table for the abstract graph API. -/
def rs97PlaneSetTaggedTable {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    ConsistencyTable (RS97PlaneSet F d) (RS97PlaneSetTaggedPoly F d) :=
  fun P => (P, T P)

/-- Agreement predicate for tagged geometric-plane table entries. -/
def rs97PlaneSetTaggedAgreeLine {d : ℕ} :
    AgreeOnLine (AffLine F d) (RS97PlaneSetTaggedPoly F d) :=
  fun _ P Q => planesAgreeOnInter P.2 Q.2
    (P.1.chart : AffPlane F d) (Q.1.chart : AffPlane F d)

/-- The incidence structure on geometric paper planes, viewed through chosen charts. -/
def rs97PlaneSetIncidenceStructure {d : ℕ} :
    IncidenceStructure (AffLine F d) (RS97PlaneSet F d) where
  LineInPlane := fun _ _ => False
  Intersect := fun P Q ℓ =>
    (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ
  Parallel := fun P Q =>
    ¬ (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d)
  parallel_symm := by
    intro P Q hP hQ
    exact hP (AffPlane.intersectByLine_symm hQ)
  intersect_symm := by
    intro P Q ℓ hℓ
    exact AffPlane.lineIntersection_symm hℓ
  intersect_of_common := by
    intro _ _ _ _ hline _
    exact False.elim hline
  intersect_or_parallel := by
    intro P Q _
    by_cases h : (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d)
    · exact Or.inl h
    · exact Or.inr h

theorem rs97PlaneSetTaggedAgreeLine_symm {d : ℕ} :
    ∀ ℓ (P Q : RS97PlaneSetTaggedPoly F d),
      rs97PlaneSetTaggedAgreeLine (F := F) ℓ P Q →
      rs97PlaneSetTaggedAgreeLine (F := F) ℓ Q P := by
  intro _ P Q h
  exact planesAgreeOnInter_symm h

theorem rs97PlaneSetTagged_consistencyGraph_iff_rs97PlaneSetGraphEdge {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (P Q : RS97PlaneSet F d) :
    consistencyGraph (rs97PlaneSetIncidenceStructure (F := F) (d := d))
      (rs97PlaneSetTaggedAgreeLine (F := F) (d := d)) (rs97PlaneSetTaggedTable T) P Q ↔
      rs97PlaneSetGraphEdge T P Q := by
  rfl

theorem rs97PlaneSetTagged_consistencyGraph_eq_rs97PlaneSetGraphEdge {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    consistencyGraph (rs97PlaneSetIncidenceStructure (F := F) (d := d))
      (rs97PlaneSetTaggedAgreeLine (F := F) (d := d)) (rs97PlaneSetTaggedTable T) =
      rs97PlaneSetGraphEdge T := by
  funext P Q
  exact propext (rs97PlaneSetTagged_consistencyGraph_iff_rs97PlaneSetGraphEdge T P Q)

theorem rs97PlaneSetPairAcceptProb_le_edgeProb_rs97PlaneSetGraphEdge
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) :
    rs97PlaneSetPairAcceptProb T ≤ edgeProb (rs97PlaneSetGraphEdge T) := by
  unfold rs97PlaneSetPairAcceptProb
  have hcond :=
    conditionalEventProb_le_eventProb_not_space_or_event
      (space := fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
      (event := rs97PlaneSetPairAccepts T)
  refine hcond.trans ?_
  rw [edgeProb_eq_eventProb]
  refine Probability.eventProb_mono ?_
  intro pq hpq
  rcases hpq with hnot | haccept
  · exact Or.inr (Or.inl hnot)
  · exact Or.inr (Or.inr haccept)

theorem isPairwiseConsistentAtLeast_rs97PlaneSetTagged_of_pairAcceptProb
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    IsPairwiseConsistentAtLeast
      (rs97PlaneSetIncidenceStructure (F := F) (d := 3))
      (rs97PlaneSetTaggedAgreeLine (F := F) (d := 3)) (rs97PlaneSetTaggedTable T) gamma := by
  unfold IsPairwiseConsistentAtLeast
  rw [rs97PlaneSetTagged_consistencyGraph_eq_rs97PlaneSetGraphEdge]
  exact hpw.trans (rs97PlaneSetPairAcceptProb_le_edgeProb_rs97PlaneSetGraphEdge T)

/--
Geometric-plane-set Claim 3 decomposition: every common graph neighbour either
meets the small endpoint agreement set or falls into the explicit residual
bad-geometry event.
-/
theorem commonNeighborProb_rs97PlaneSetGraphEdge_le_meetsAgree_add_badGeometry {d : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {P Q : RS97PlaneSet F d} {ℓP ℓQ : AffLine F 2}
    (hcharts : IntersectionLineCharts
      (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓP ℓQ)
    (hnot : ¬ rs97PlaneSetGraphEdge T P Q) :
    commonNeighborProb (rs97PlaneSetGraphEdge T) P Q ≤
      eventProb (fun W : RS97PlaneSet F d =>
        planeMeetsTwoLineAgreeSet (rs97PlaneSetTableAsRaw T)
          (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓP ℓQ
          (W.chart : AffPlane F d)) +
        eventProb (fun W : RS97PlaneSet F d =>
          planePairGraphBadGeometry (P.chart : AffPlane F d) (Q.chart : AffPlane F d)
            ℓP (W.chart : AffPlane F d)) := by
  rw [commonNeighborProb_eq_eventProb]
  have hcover :
      ∀ W : RS97PlaneSet F d,
        rs97PlaneSetGraphEdge T P W ∧ rs97PlaneSetGraphEdge T W Q →
          planeMeetsTwoLineAgreeSet (rs97PlaneSetTableAsRaw T)
            (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓP ℓQ
            (W.chart : AffPlane F d) ∨
            planePairGraphBadGeometry (P.chart : AffPlane F d) (Q.chart : AffPlane F d)
              ℓP (W.chart : AffPlane F d) ∨ False := by
    intro W hW
    let Traw : AffPlane F d → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw T
    have hrawPW :
        planePairGraphEdge Traw (P.chart : AffPlane F d) (W.chart : AffPlane F d) :=
      planePairGraphEdge_rs97PlaneSetTableAsRaw_of_rs97PlaneSetGraphEdge hW.1
    have hrawWQ :
        planePairGraphEdge Traw (W.chart : AffPlane F d) (Q.chart : AffPlane F d) :=
      planePairGraphEdge_rs97PlaneSetTableAsRaw_of_rs97PlaneSetGraphEdge hW.2
    by_cases hbad : planePairGraphBadGeometry
        (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓP
        (W.chart : AffPlane F d)
    · exact Or.inr (Or.inl hbad)
    · have hPW_ne : (P.chart : AffPlane F d) ≠ (W.chart : AffPlane F d) := by
        intro hchart
        have hPW : P = W := RS97PlaneSet.chart_injective hchart
        subst W
        exact hnot hW.2
      have hWQ_ne : (W.chart : AffPlane F d) ≠ (Q.chart : AffPlane F d) := by
        intro hchart
        have hWQ : W = Q := RS97PlaneSet.chart_injective hchart
        subst W
        exact hnot hW.1
      have hPW_inter : (P.chart : AffPlane F d).intersectByLine (W.chart : AffPlane F d) := by
        by_contra hPW_inter
        exact hbad (Or.inl ⟨hPW_ne, hPW_inter⟩)
      have hWQ_inter : (W.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d) := by
        by_contra hWQ_inter
        exact hbad (Or.inr (Or.inl ⟨hWQ_ne, hWQ_inter⟩))
      have hmeet : planeMeetsIntersectionChart
          (P.chart : AffPlane F d) ℓP (W.chart : AffPlane F d) := by
        by_contra hmiss
        exact hbad (Or.inr (Or.inr hmiss))
      exact Or.inl
        (planeMeetsTwoLineAgreeSet_of_meetsIntersectionChart_of_not_disagree
          hmeet
          (not_planeMeetsTwoLineDisagreeSet_of_sampled_graph_common_neighbor hcharts
            hPW_ne hPW_inter hWQ_ne hWQ_inter hrawPW hrawWQ))
  have h := Probability.eventProb_union3_le
    (Bad := fun W : RS97PlaneSet F d =>
      rs97PlaneSetGraphEdge T P W ∧ rs97PlaneSetGraphEdge T W Q)
    (A := fun W : RS97PlaneSet F d =>
      planeMeetsTwoLineAgreeSet (rs97PlaneSetTableAsRaw T)
        (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓP ℓQ
        (W.chart : AffPlane F d))
    (B := fun W : RS97PlaneSet F d =>
      planePairGraphBadGeometry (P.chart : AffPlane F d) (Q.chart : AffPlane F d)
        ℓP (W.chart : AffPlane F d))
    (C := fun _W : RS97PlaneSet F d => False) hcover
  simpa using h

theorem RS97PlaneSetTableDegreeLE.eventProb_planeMeetsTwoLineAgreeSet_le_of_not_graphEdge
    {r : ℕ} {T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    (hT : RS97PlaneSetTableDegreeLE T r)
    {P Q : RS97PlaneSet F 3} {ℓ : AffLine F 3} {ℓP ℓQ : AffLine F 2}
    (hline : (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3) ℓ)
    (hcharts : IntersectionLineCharts
      (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP ℓQ)
    (hnot : ¬ rs97PlaneSetGraphEdge T P Q) :
    eventProb (fun W : RS97PlaneSet F 3 =>
      planeMeetsTwoLineAgreeSet (rs97PlaneSetTableAsRaw T)
        (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP ℓQ
        (W.chart : AffPlane F 3)) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  let Traw : AffPlane F 3 → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw T
  have hrawDeg : PlaneTableDegreeLE Traw r :=
    RS97PlaneSetTableDegreeLE.asRaw hT
  have hrawNot :
      ¬ planePairGraphEdge Traw (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) := by
    intro hraw
    exact hnot (rs97PlaneSetGraphEdge_of_planePairGraphEdge_rs97PlaneSetTableAsRaw hraw)
  have hmeet :=
    eventProb_RS97PlaneSet_planeMeetsTwoLineAgreeSet_le_card_div
      (F := F) Traw (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP ℓQ
  have hcard := hrawDeg.twoLineAgreeSet_card_le_of_not_planePairGraphEdge
    hline hcharts hrawNot
  refine hmeet.trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

theorem RS97PlaneSetTableDegreeLE.commonNeighborProb_rs97PlaneSetGraphEdge_le_alpha_add_badGeometry
    {r : ℕ} {T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    (hT : RS97PlaneSetTableDegreeLE T r)
    {P Q : RS97PlaneSet F 3} {ℓ : AffLine F 3} {ℓP ℓQ : AffLine F 2}
    (hline : (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3) ℓ)
    (hcharts : IntersectionLineCharts
      (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP ℓQ)
    (hnot : ¬ rs97PlaneSetGraphEdge T P Q) :
    commonNeighborProb (rs97PlaneSetGraphEdge T) P Q ≤
      (r : ℝ) / (Fintype.card F : ℝ) +
        eventProb (fun W : RS97PlaneSet F 3 =>
          planePairGraphBadGeometry (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3)
            ℓP (W.chart : AffPlane F 3)) := by
  calc
    commonNeighborProb (rs97PlaneSetGraphEdge T) P Q
        ≤ eventProb (fun W : RS97PlaneSet F 3 =>
            planeMeetsTwoLineAgreeSet (rs97PlaneSetTableAsRaw T)
              (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) ℓP ℓQ
              (W.chart : AffPlane F 3)) +
            eventProb (fun W : RS97PlaneSet F 3 =>
              planePairGraphBadGeometry (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3)
                ℓP (W.chart : AffPlane F 3)) :=
          commonNeighborProb_rs97PlaneSetGraphEdge_le_meetsAgree_add_badGeometry
            T hcharts hnot
    _ ≤ (r : ℝ) / (Fintype.card F : ℝ) +
        eventProb (fun W : RS97PlaneSet F 3 =>
          planePairGraphBadGeometry (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3)
            ℓP (W.chart : AffPlane F 3)) := by
          have hsmall := hT.eventProb_planeMeetsTwoLineAgreeSet_le_of_not_graphEdge
            hline hcharts hnot
          nlinarith

/--
For geometric paper planes, graph edges imply faithful agreement on the common
point set without any duplicate-chart side condition.
-/
theorem planesAgreeOnInter_of_rs97PlaneSetGraphEdge
    {T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {P Q : RS97PlaneSet F 3}
    (hedge : rs97PlaneSetGraphEdge T P Q) :
    planesAgreeOnInter (T P) (T Q)
      (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) := by
  rcases hedge with hpq | hdefault | haccept
  · subst Q
    exact planesAgreeOnInter_self_of_indep (T P) (P.chart : AffPlane F 3) P.chart.property
  · by_cases hpq : P = Q
    · subst Q
      exact planesAgreeOnInter_self_of_indep (T P) (P.chart : AffPlane F 3) P.chart.property
    · have hpoints :
          (P.chart : AffPlane F 3).points ≠ (Q.chart : AffPlane F 3).points := by
        intro hpts
        exact hpq (RS97PlaneSet.ext_of_chart_points_eq hpts)
      exact planesAgreeOnInter_of_not_intersectByLine_of_indep_of_points_ne
        P.chart.property Q.chart.property hpoints hdefault
  · rcases haccept with ⟨_ℓ, _hline, hagree⟩
    exact hagree

theorem pairwisePlanesAgreeOnInter_of_rs97PlaneSetGraphClique
    (Y : Finset (RS97PlaneSet F 3)) {T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q) :
    ∀ P ∈ Y, ∀ Q ∈ Y,
      planesAgreeOnInter (T P) (T Q)
        (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) := by
  intro P hP Q hQ
  exact planesAgreeOnInter_of_rs97PlaneSetGraphEdge (hclique P hP Q hQ)

theorem planesAgreeOnInter_rs97PlaneSetRechartTable
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    {P Q : RS97PlaneSet F 3} {p q : AffPlane F 3}
    (hp : p.points = P.1) (hq : q.points = Q.1)
    (hedge : rs97PlaneSetGraphEdge T P Q) :
    planesAgreeOnInter
      (rs97PlaneSetRechartTable T r hTdeg P p)
      (rs97PlaneSetRechartTable T r hTdeg Q q) p q := by
  have hP :
      restrictsToPlane
        ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
          MvPolynomial (Fin 3) F)
        (P.chart : AffPlane F 3) (T P) := by
    simpa [RS97PlaneSet.restrictsTo] using
      rs97PlaneSetLocalExtension_restrictsTo T r hTdeg P
  have hQ :
      restrictsToPlane
        ((rs97PlaneSetLocalExtension T r hTdeg Q : RS97Encoding F 3 r) :
          MvPolynomial (Fin 3) F)
        (Q.chart : AffPlane F 3) (T Q) := by
    simpa [RS97PlaneSet.restrictsTo] using
      rs97PlaneSetLocalExtension_restrictsTo T r hTdeg Q
  have hagree :
      planesAgreeOnInter (T P) (T Q)
        (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) :=
    planesAgreeOnInter_of_rs97PlaneSetGraphEdge hedge
  have hp_chart : p.points = (P.chart : AffPlane F 3).points := by
    rw [hp, ← RS97PlaneSet.chart_points P]
  have hq_chart : q.points = (Q.chart : AffPlane F 3).points := by
    rw [hq, ← RS97PlaneSet.chart_points Q]
  simpa [rs97PlaneSetRechartTable] using
    planesAgreeOnInter_restrictToPlanePolynomial_of_restrictsToPlane
      hP hQ hagree hp_chart hq_chart

/-- Geometric-plane-set entries induced by the same global encoding agree on intersections. -/
theorem planesAgreeOnInter_of_common_rs97PlaneSetEncoding {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (P Q : RS97PlaneSet F d) (g : RS97Encoding F d r)
    (hP : P.restrictsTo T g) (hQ : Q.restrictsTo T g) :
    planesAgreeOnInter (T P) (T Q)
      (P.chart : AffPlane F d) (Q.chart : AffPlane F d) := by
  intro x st su hst hsu
  have hPst := hP st
  have hQsu := hQ su
  rw [← hPst, ← hQsu, hst, hsu]

/-- A sampled geometric-plane-set pair with a common restricting encoding accepts. -/
theorem rs97PlaneSetPairAccepts_of_common_encoding {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {P Q : RS97PlaneSet F d} {g : RS97Encoding F d r}
    (hline : (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d))
    (hP : P.restrictsTo T g) (hQ : Q.restrictsTo T g) :
    rs97PlaneSetPairAccepts T (P, Q) := by
  obtain ⟨ℓ, hℓ⟩ := hline
  exact ⟨ℓ, hℓ, planesAgreeOnInter_of_common_rs97PlaneSetEncoding T P Q g hP hQ⟩

/-- Same-label probability of a point-set `[T,e]` extension on the `S₂` sampler. -/
def rs97PlaneSetExtensionSameLabelProb {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = A pq.2)

/--
Sampled accepting plane pairs whose extension labels disagree, over the genuine
`S₂` line-intersecting pair sampler.
-/
def rs97PlaneSetExtensionAcceptDiffProb {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (A : RS97PlaneSet F d → RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      rs97PlaneSetPairAccepts T pq ∧ A pq.1 ≠ A pq.2)

/-- A point-set `[T,e]` extension with same-label mass at least `eta`. -/
def rs97PlaneSetGloballyConsistentAtLeast {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (eta : ℝ) : Prop :=
  ∃ A : RS97PlaneSet F d → RS97Encoding F d r,
    (∀ P : RS97PlaneSet F d, P.restrictsTo T (A P)) ∧
    eta ≤ rs97PlaneSetExtensionSameLabelProb A

theorem rs97PlaneSetExtensionSameLabelProb_ge_eventProb_sub_not_intersect {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) :
    eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = A pq.2) -
        eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          ¬ (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)) ≤
      rs97PlaneSetExtensionSameLabelProb A := by
  unfold rs97PlaneSetExtensionSameLabelProb
  exact conditionalEventProb_ge_eventProb_sub_not_space
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = A pq.2)

theorem rs97PlaneSetGloballyConsistentAtLeast_of_eventProb_sameLabel_sub_not_intersect
    {d r : ℕ} {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {eta : ℝ}
    (A : RS97PlaneSet F d → RS97Encoding F d r)
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P))
    (heta :
      eta ≤ eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = A pq.2) -
        eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          ¬ (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T eta := by
  exact ⟨A, hA,
    heta.trans (rs97PlaneSetExtensionSameLabelProb_ge_eventProb_sub_not_intersect A)⟩

theorem rs97PlaneSetGloballyConsistentAtLeast_of_basic_globalConsistentAtLeast {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {eta etaAll : ℝ}
    (hall : IsGloballyConsistentAtLeast (rs97PlaneSetTaggedTable T) (RS97Encoding F d r)
      (fun P g => P.restrictsTo T g) etaAll)
    (heta : eta ≤ etaAll -
      eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
        ¬ (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T eta := by
  rcases hall with ⟨A, hA, hsame⟩
  have hsameEvent :
      ((Finset.univ.filter
          (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = A pq.2)).card : ℝ) /
          ((Fintype.card (RS97PlaneSet F d) : ℝ) ^ 2) =
        eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = A pq.2) := by
    rw [← edgeProb_eq_eventProb (fun P Q : RS97PlaneSet F d => A P = A Q)]
    unfold edgeProb
    simp
  rw [hsameEvent] at hsame
  have htarget :
      eta ≤ eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = A pq.2) -
        eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          ¬ (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)) := by
    nlinarith
  exact rs97PlaneSetGloballyConsistentAtLeast_of_eventProb_sameLabel_sub_not_intersect A hA htarget

theorem rs97PlaneSetPairAccepts_of_extension_same {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {A : RS97PlaneSet F d → RS97Encoding F d r}
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P))
    {P Q : RS97PlaneSet F d}
    (hline : (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d))
    (hsame : A P = A Q) :
    rs97PlaneSetPairAccepts T (P, Q) := by
  refine rs97PlaneSetPairAccepts_of_common_encoding hline (hA P) ?_
  rw [hsame]
  exact hA Q

theorem rs97PlaneSetPairAcceptProb_ge_of_globallyConsistentAtLeast {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {eta : ℝ}
    (hT : rs97PlaneSetGloballyConsistentAtLeast (r := r) T eta) :
    eta ≤ rs97PlaneSetPairAcceptProb T := by
  rcases hT with ⟨A, hA, heta⟩
  refine heta.trans ?_
  unfold rs97PlaneSetExtensionSameLabelProb rs97PlaneSetPairAcceptProb
  refine conditionalEventProb_mono_on ?_
  intro pq hspace hsame
  exact rs97PlaneSetPairAccepts_of_extension_same hA hspace hsame

/-- Lowering the requested same-label mass preserves global consistency. -/
theorem rs97PlaneSetGloballyConsistentAtLeast_mono
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d r : ℕ}
    {T : RS97PlaneSet K d → MvPolynomial (Fin 2) K} {eta eta' : ℝ}
    (heta : eta ≤ eta')
    (hglobal : rs97PlaneSetGloballyConsistentAtLeast (r := r) T eta') :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T eta := by
  rcases hglobal with ⟨A, hA, hmass⟩
  exact ⟨A, hA, heta.trans hmass⟩

theorem rs97PlaneSetGloballyConsistentAtLeast_zero_of_degreeLE {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T 0 := by
  classical
  choose A hA using fun P : RS97PlaneSet F d => RS97PlaneSet.exists_restrictsTo hTdeg P
  refine ⟨A, hA, ?_⟩
  exact conditionalEventProb_nonneg _ _

/-- Fraction of geometric paper planes on which an encoding agrees with the table. -/
def rs97PlaneSetEncodingSupportFraction {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r) : ℝ :=
  eventProb (fun P : RS97PlaneSet F d => P.restrictsTo T g)

/-- RS97 `T`-permissible encodings over the genuine plane set `S₂`. -/
def rs97PlaneSetTPermissible {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) : Prop :=
  delta ≤ rs97PlaneSetEncodingSupportFraction T g

/-- A single geometric plane entry is explained by some `T`-permissible encoding. -/
def rs97PlaneSetPlanewisePermissible {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (P : RS97PlaneSet F d) : Prop :=
  ∃ g : RS97Encoding F d r,
    rs97PlaneSetTPermissible T delta g ∧ P.restrictsTo T g

/-- A geometric plane pair belongs to the support of some `T`-permissible encoding. -/
def rs97PlaneSetSupportedByPermissible {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (P Q : RS97PlaneSet F d) : Prop :=
  ∃ g : RS97Encoding F d r,
    rs97PlaneSetTPermissible T delta g ∧ P.restrictsTo T g ∧ Q.restrictsTo T g

/-- The literal Ppcp49/Raz--Safra Lemma 4.6 bad pair event:
the sampled line-intersecting pair accepts, but the two plane entries are not
both individually `delta`-planewise permissible. -/
def rs97PlaneSetPairNotBothPlanewise {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (pq : RS97PlaneSet F d × RS97PlaneSet F d) : Prop :=
  rs97PlaneSetPairAccepts T pq ∧
    ¬ (rs97PlaneSetPlanewisePermissible (r := r) T delta pq.1 ∧
      rs97PlaneSetPlanewisePermissible (r := r) T delta pq.2)

/-- Conditional mass of the literal Lemma 4.6 not-both-planewise accepting
pair event over line-intersecting genuine planes. -/
def rs97PlaneSetNotBothPlanewiseAcceptProb {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  conditionalEventProb
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (rs97PlaneSetPairNotBothPlanewise (r := r) T delta)

/-- Fraction of accepting genuine-plane pairs not explained by any permissible encoding. -/
def rs97PlaneSetImpermissibleAcceptProb {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  conditionalEventProb
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      rs97PlaneSetPairAccepts T pq ∧
        ¬ rs97PlaneSetSupportedByPermissible (r := r) T delta pq.1 pq.2)

/-- The literal not-both-planewise bad event is contained in the stronger
common-support impermissible event. -/
theorem rs97PlaneSetNotBothPlanewiseAcceptProb_le_impermissibleAcceptProb {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) T delta ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) T delta := by
  unfold rs97PlaneSetNotBothPlanewiseAcceptProb
    rs97PlaneSetImpermissibleAcceptProb rs97PlaneSetPairNotBothPlanewise
  refine conditionalEventProb_mono ?_
  intro pq hpq
  rcases hpq with ⟨haccept, hnotBoth⟩
  refine ⟨haccept, ?_⟩
  intro hcommon
  rcases hcommon with ⟨g, hgperm, hgP, hgQ⟩
  exact hnotBoth
    ⟨⟨g, hgperm, hgP⟩, ⟨g, hgperm, hgQ⟩⟩

/--
Same-label sampled pairs whose common extension label is not `T`-permissible,
over the genuine `S₂` plane-pair sampler.
-/
def rs97PlaneSetExtensionSmallLabelPairProb {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (A : RS97PlaneSet F d → RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      A pq.1 = A pq.2 ∧ ¬ rs97PlaneSetTPermissible T delta (A pq.1))

/-- Fraction of genuine paper planes assigned one fixed extension label. -/
def rs97PlaneSetExtensionLabelClassFraction {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (g : RS97Encoding F d r) : ℝ :=
  eventProb (fun P : RS97PlaneSet F d => A P = g)

/-- Probability that both sampled genuine paper planes carry one fixed extension label. -/
def rs97PlaneSetExtensionLabelPairProb {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (g : RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (fun pq : RS97PlaneSet F d × RS97PlaneSet F d => A pq.1 = g ∧ A pq.2 = g)

/-- Total genuine-plane sampled-pair mass for a selected family of extension labels. -/
def rs97PlaneSetExtensionLabelPairMass {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop) :
    ℝ := by
  classical
  exact ∑ g : RS97Encoding F d r,
    if Bad g then rs97PlaneSetExtensionLabelPairProb A g else 0

/-- Independent-pair collision mass of an extension after restricting to a label family. -/
def rs97PlaneSetExtensionLabelCollisionMass {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop) :
    ℝ := by
  classical
  exact
    ∑ g : RS97Encoding F d r,
      if Bad g then
        rs97PlaneSetExtensionLabelClassFraction A g *
          rs97PlaneSetExtensionLabelClassFraction A g
      else
        0

theorem rs97PlaneSetExtensionLabelClassFraction_le_support {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (g : RS97Encoding F d r)
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P)) :
    rs97PlaneSetExtensionLabelClassFraction A g ≤
      rs97PlaneSetEncodingSupportFraction T g := by
  unfold rs97PlaneSetExtensionLabelClassFraction rs97PlaneSetEncodingSupportFraction
  exact Probability.eventProb_mono (fun P hP => by
    rw [← hP]
    exact hA P)

theorem rs97PlaneSetExtensionLabelClassFraction_lt_of_not_permissible {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (g : RS97Encoding F d r) {delta : ℝ}
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P))
    (hnot : ¬ rs97PlaneSetTPermissible T delta g) :
    rs97PlaneSetExtensionLabelClassFraction A g < delta := by
  have hle := rs97PlaneSetExtensionLabelClassFraction_le_support A g hA
  unfold rs97PlaneSetTPermissible at hnot
  exact hle.trans_lt (lt_of_not_ge hnot)

theorem rs97PlaneSetExtensionLabelClassFraction_nonneg {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (g : RS97Encoding F d r) :
    0 ≤ rs97PlaneSetExtensionLabelClassFraction A g := by
  unfold rs97PlaneSetExtensionLabelClassFraction
  exact Probability.eventProb_nonneg _

theorem rs97PlaneSetExtensionSameBadLabelPairProb_eq_labelPairMass {d r : ℕ}
    (A : RS97PlaneSet F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop) :
    conditionalEventProb
      (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
        (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
      (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
        A pq.1 = A pq.2 ∧ Bad (A pq.1)) =
      rs97PlaneSetExtensionLabelPairMass A Bad := by
  classical
  let space : RS97PlaneSet F d × RS97PlaneSet F d → Prop :=
    fun pq => (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)
  let byLabel : RS97Encoding F d r → RS97PlaneSet F d × RS97PlaneSet F d → Prop :=
    fun g pq => A pq.1 = g ∧ A pq.2 = g ∧ Bad g
  have hsame :
      (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          A pq.1 = A pq.2 ∧ Bad (A pq.1)) =
        fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          ∃ g : RS97Encoding F d r, byLabel g pq := by
    funext pq
    apply propext
    constructor
    · intro hpq
      exact ⟨A pq.1, rfl, hpq.1.symm, hpq.2⟩
    · rintro ⟨g, hp, hq, hBad⟩
      constructor
      · rw [hp, hq]
      · rwa [hp]
  rw [hsame]
  rw [conditionalEventProb_exists_eq_sum_of_unique space byLabel]
  · unfold rs97PlaneSetExtensionLabelPairMass
    apply Finset.sum_congr rfl
    intro g _hg
    by_cases hBad : Bad g
    · simp [hBad, byLabel, rs97PlaneSetExtensionLabelPairProb, space]
    · have hzero : conditionalEventProb space (byLabel g) = 0 := by
        refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
        intro pq _ hpq
        exact hBad hpq.2.2
      simp [hBad, hzero]
  · intro pq _hspace g h hg hh
    exact hg.1.symm.trans hh.1

theorem rs97PlaneSetExtensionSmallLabelPairProb_eq_labelPairMass {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (A : RS97PlaneSet F d → RS97Encoding F d r) :
    rs97PlaneSetExtensionSmallLabelPairProb T delta A =
      rs97PlaneSetExtensionLabelPairMass A
        (fun g => ¬ rs97PlaneSetTPermissible T delta g) := by
  simpa [rs97PlaneSetExtensionSmallLabelPairProb] using
    rs97PlaneSetExtensionSameBadLabelPairProb_eq_labelPairMass A
      (fun g : RS97Encoding F d r => ¬ rs97PlaneSetTPermissible T delta g)

theorem sum_rs97PlaneSetExtensionLabelClassFraction_eq_one {d r : ℕ}
    [Nonempty (RS97PlaneSet F d)]
    (A : RS97PlaneSet F d → RS97Encoding F d r) :
    (∑ g : RS97Encoding F d r, rs97PlaneSetExtensionLabelClassFraction A g) = 1 := by
  unfold rs97PlaneSetExtensionLabelClassFraction
  exact Probability.sum_eventProb_eq_one_of_unique A

theorem rs97PlaneSetExtensionLabelCollisionMass_le_of_small {d r : ℕ}
    [Nonempty (RS97PlaneSet F d)]
    (A : RS97PlaneSet F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop)
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (hsmall : ∀ g : RS97Encoding F d r,
      Bad g → rs97PlaneSetExtensionLabelClassFraction A g < delta) :
    rs97PlaneSetExtensionLabelCollisionMass A Bad ≤ delta := by
  classical
  unfold rs97PlaneSetExtensionLabelCollisionMass
  calc
    (∑ g : RS97Encoding F d r,
        if Bad g then
          rs97PlaneSetExtensionLabelClassFraction A g *
            rs97PlaneSetExtensionLabelClassFraction A g
        else
          0)
        ≤ ∑ g : RS97Encoding F d r,
            delta * rs97PlaneSetExtensionLabelClassFraction A g := by
          refine Finset.sum_le_sum ?_
          intro g _hg
          by_cases hBad : Bad g
          · simp [hBad]
            have hmass_nonneg := rs97PlaneSetExtensionLabelClassFraction_nonneg A g
            have hmass_le : rs97PlaneSetExtensionLabelClassFraction A g ≤ delta :=
              le_of_lt (hsmall g hBad)
            nlinarith
          · simp [hBad]
            exact mul_nonneg hdelta (rs97PlaneSetExtensionLabelClassFraction_nonneg A g)
    _ = delta * ∑ g : RS97Encoding F d r,
          rs97PlaneSetExtensionLabelClassFraction A g := by
      rw [Finset.mul_sum]
    _ = delta := by
      rw [sum_rs97PlaneSetExtensionLabelClassFraction_eq_one A]
      ring

/--
Small labels have at most `delta` mass under the independent ordered-pair
sampler on the genuine paper plane set, in every ambient dimension.  This is
the finite graph-counting part of RS97's limited-pluralism step; comparing the
line-intersecting plane-pair sampler to this independent-pair bound is a separate
Grassmann-sampler estimate.
-/
theorem eventProb_rs97PlaneSet_extension_same_nonpermissible_le_delta {d r : ℕ}
    [Nonempty (RS97PlaneSet F d)]
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    (A : RS97PlaneSet F d → RS97Encoding F d r)
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P)) (hdelta : 0 ≤ delta) :
    eventProb (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      A pq.1 = A pq.2 ∧ ¬ rs97PlaneSetTPermissible T delta (A pq.1)) ≤ delta := by
  classical
  have hsmall :=
    PCP.Graph.eventProb_sameNonlargePart_le
      (V := RS97PlaneSet F d) (ι := RS97Encoding F d r) A hdelta
  refine (Probability.eventProb_mono ?_).trans hsmall
  intro pq hpq
  refine ⟨hpq.1, ?_⟩
  simpa [PCP.Graph.partMass, rs97PlaneSetExtensionLabelClassFraction] using
    rs97PlaneSetExtensionLabelClassFraction_lt_of_not_permissible
      A (A pq.1) hA hpq.2

theorem rs97PlaneSetImpermissibleAccepts_imp_extension_diff_or_small_label {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {A : RS97PlaneSet F d → RS97Encoding F d r}
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P))
    {pq : RS97PlaneSet F d × RS97PlaneSet F d}
    (hpq : rs97PlaneSetPairAccepts T pq ∧
      ¬ rs97PlaneSetSupportedByPermissible (r := r) T delta pq.1 pq.2) :
    (rs97PlaneSetPairAccepts T pq ∧ A pq.1 ≠ A pq.2) ∨
      (A pq.1 = A pq.2 ∧ ¬ rs97PlaneSetTPermissible T delta (A pq.1)) := by
  by_cases hsame : A pq.1 = A pq.2
  · by_cases hperm : rs97PlaneSetTPermissible T delta (A pq.1)
    · exfalso
      exact hpq.2 ⟨A pq.1, hperm, hA pq.1, by
        rw [hsame]
        exact hA pq.2⟩
    · exact Or.inr ⟨hsame, hperm⟩
  · exact Or.inl ⟨hpq.1, hsame⟩

theorem rs97PlaneSetImpermissibleAcceptProb_le_extension_diff_add_small_label {d r : ℕ}
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (A : RS97PlaneSet F d → RS97Encoding F d r)
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P)) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
      rs97PlaneSetExtensionAcceptDiffProb T A +
        rs97PlaneSetExtensionSmallLabelPairProb T delta A := by
  unfold rs97PlaneSetImpermissibleAcceptProb
    rs97PlaneSetExtensionAcceptDiffProb rs97PlaneSetExtensionSmallLabelPairProb
  refine (conditionalEventProb_mono
    (event' := fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (rs97PlaneSetPairAccepts T pq ∧ A pq.1 ≠ A pq.2) ∨
        (A pq.1 = A pq.2 ∧ ¬ rs97PlaneSetTPermissible T delta (A pq.1))) ?_).trans ?_
  · intro pq hpq
    exact rs97PlaneSetImpermissibleAccepts_imp_extension_diff_or_small_label hA hpq
  · exact conditionalEventProb_or_le _ _ _

theorem rs97PlaneSetExtensionAcceptDiffProb_add_sameLabelProb_eq_pairAcceptProb {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    (A : RS97PlaneSet F d → RS97Encoding F d r)
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P)) :
    rs97PlaneSetExtensionAcceptDiffProb T A +
        rs97PlaneSetExtensionSameLabelProb A =
      rs97PlaneSetPairAcceptProb T := by
  unfold rs97PlaneSetExtensionAcceptDiffProb rs97PlaneSetExtensionSameLabelProb
    rs97PlaneSetPairAcceptProb
  refine conditionalEventProb_and_not_add_eq_of_imp ?_
  intro pq hspace hsame
  exact rs97PlaneSetPairAccepts_of_extension_same hA hspace hsame

theorem rs97PlaneSetExtensionAcceptDiffProb_le_of_sameLabelProb_ge_sub {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {A : RS97PlaneSet F d → RS97Encoding F d r} {epsilon : ℝ}
    (hA : ∀ P : RS97PlaneSet F d, P.restrictsTo T (A P))
    (hsame : rs97PlaneSetPairAcceptProb T - epsilon ≤
      rs97PlaneSetExtensionSameLabelProb A) :
    rs97PlaneSetExtensionAcceptDiffProb T A ≤ epsilon := by
  have hsum := rs97PlaneSetExtensionAcceptDiffProb_add_sameLabelProb_eq_pairAcceptProb A hA
  nlinarith

theorem exists_rs97PlaneSetExtensionAcceptDiffProb_le_of_globallyConsistentAtLeast
    {d r : ℕ} {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {epsilon : ℝ}
    (hT : rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (rs97PlaneSetPairAcceptProb T - epsilon)) :
    ∃ A : RS97PlaneSet F d → RS97Encoding F d r,
      (∀ P : RS97PlaneSet F d, P.restrictsTo T (A P)) ∧
      rs97PlaneSetExtensionAcceptDiffProb T A ≤ epsilon := by
  rcases hT with ⟨A, hA, hsame⟩
  exact ⟨A, hA, rs97PlaneSetExtensionAcceptDiffProb_le_of_sameLabelProb_ge_sub hA hsame⟩

theorem exists_rs97PlaneSetImpermissibleAcceptProb_le_globalGap_add_smallLabel
    {d r : ℕ} {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta epsilon : ℝ}
    (hT : rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (rs97PlaneSetPairAcceptProb T - epsilon)) :
    ∃ A : RS97PlaneSet F d → RS97Encoding F d r,
      (∀ P : RS97PlaneSet F d, P.restrictsTo T (A P)) ∧
      rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
        epsilon + rs97PlaneSetExtensionSmallLabelPairProb T delta A := by
  rcases exists_rs97PlaneSetExtensionAcceptDiffProb_le_of_globallyConsistentAtLeast hT with
    ⟨A, hA, hdiff⟩
  have hdecomp :=
    rs97PlaneSetImpermissibleAcceptProb_le_extension_diff_add_small_label T delta A hA
  refine ⟨A, hA, ?_⟩
  nlinarith

theorem rs97PlaneSetPairAcceptProb_le_impermissibleAcceptProb_of_no_permissible {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    (hno : ¬ ∃ g : RS97Encoding F d r, delta ≤ rs97PlaneSetEncodingSupportFraction T g) :
    rs97PlaneSetPairAcceptProb T ≤ rs97PlaneSetImpermissibleAcceptProb (r := r) T delta := by
  unfold rs97PlaneSetPairAcceptProb rs97PlaneSetImpermissibleAcceptProb
  refine conditionalEventProb_mono ?_
  intro pq hpq
  exact ⟨hpq, fun hsupport => by
    rcases hsupport with ⟨g, hg, _hP, _hQ⟩
    exact hno ⟨g, hg⟩⟩

theorem exists_rs97PlaneSetEncodingSupportFraction_ge_of_accept_gt_impermissible_bound
    {d r : ℕ} {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {C B gamma : ℝ}
    (hC : 0 < C) (hB : 0 ≤ B)
    (hbound : ∀ {delta : ℝ}, 0 ≤ delta →
      rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤ C * (B + delta))
    (hthreshold : (2 * C) * B < gamma)
    (haccept : gamma < rs97PlaneSetPairAcceptProb T) :
    ∃ g : RS97Encoding F d r,
      gamma / (2 * C) ≤ rs97PlaneSetEncodingSupportFraction T g := by
  classical
  by_contra hno
  have hgamma_pos : 0 < gamma := by
    have hleft_nonneg : 0 ≤ (2 * C) * B := by nlinarith [hC, hB]
    exact lt_of_le_of_lt hleft_nonneg hthreshold
  have hdelta_nonneg : 0 ≤ gamma / (2 * C) := by
    exact div_nonneg (le_of_lt hgamma_pos) (by nlinarith [hC])
  have haccept_le_imp :
      rs97PlaneSetPairAcceptProb T ≤
        rs97PlaneSetImpermissibleAcceptProb (r := r) T (gamma / (2 * C)) :=
    rs97PlaneSetPairAcceptProb_le_impermissibleAcceptProb_of_no_permissible hno
  have hle : rs97PlaneSetPairAcceptProb T ≤ C * (B + gamma / (2 * C)) :=
    haccept_le_imp.trans (hbound hdelta_nonneg)
  have hbound_lt : C * (B + gamma / (2 * C)) < gamma := by
    have hCne : C ≠ 0 := ne_of_gt hC
    have hdelta_eq : C * (gamma / (2 * C)) = gamma / 2 := by
      field_simp [hCne]
    nlinarith [hthreshold, hdelta_eq]
  nlinarith [haccept, hle, hbound_lt]

omit [Fintype F] [DecidableEq F] in
/-- Two plane table entries induced by the same global encoding agree on intersections. -/
theorem planesAgreeOnInter_of_common_encoding {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (p q : AffPlane F d) (g : RS97Encoding F d r)
    (hp : g.restrictsTo T p) (hq : g.restrictsTo T q) :
    planesAgreeOnInter (T p) (T q) p q := by
  intro x st su hst hsu
  have hpst := hp st
  have hqsu := hq su
  rw [← hpst, ← hqsu, hst, hsu]

omit [Fintype F] [DecidableEq F] in
/-- Genuine-plane entries induced by the same global encoding agree on intersections. -/
theorem planesAgreeOnInter_of_common_rs97PlaneEncoding {d r : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F)
    (p q : RS97Plane F d) (g : RS97Encoding F d r)
    (hp : p.restrictsTo T g) (hq : q.restrictsTo T g) :
    planesAgreeOnInter (T p) (T q) (p : AffPlane F d) (q : AffPlane F d) := by
  intro x st su hst hsu
  have hpst := hp st
  have hqsu := hq su
  rw [← hpst, ← hqsu, hst, hsu]

omit [Fintype F] [DecidableEq F] in
/-- A sampled genuine-plane pair with a common restricting encoding accepts. -/
theorem rs97PlanePairAccepts_of_common_encoding {d r : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F}
    {p q : RS97Plane F d} {g : RS97Encoding F d r}
    (hline : (p : AffPlane F d).intersectByLine (q : AffPlane F d))
    (hp : p.restrictsTo T g) (hq : q.restrictsTo T g) :
    rs97PlanePairAccepts T (p, q) := by
  obtain ⟨ℓ, hℓ⟩ := hline
  exact ⟨ℓ, hℓ, planesAgreeOnInter_of_common_rs97PlaneEncoding T p q g hp hq⟩

/-- Same-label probability of a genuine `[T,e]` extension on the `S₂` sampler. -/
def rs97PlaneExtensionSameLabelProb {d r : ℕ}
    (A : RS97Plane F d → RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : RS97Plane F d × RS97Plane F d =>
      (pq.1 : AffPlane F d).intersectByLine (pq.2 : AffPlane F d))
    (fun pq : RS97Plane F d × RS97Plane F d => A pq.1 = A pq.2)

/-- A genuine `[T,e]` extension with same-label mass at least `eta`. -/
def rs97PlaneGloballyConsistentAtLeast {d r : ℕ}
    (T : RS97Plane F d → MvPolynomial (Fin 2) F) (eta : ℝ) : Prop :=
  ∃ A : RS97Plane F d → RS97Encoding F d r,
    (∀ p : RS97Plane F d, p.restrictsTo T (A p)) ∧
    eta ≤ rs97PlaneExtensionSameLabelProb A

omit [DecidableEq F] in
theorem rs97PlaneExtensionSameLabelProb_ge_eventProb_sub_not_intersect {d r : ℕ}
    (A : RS97Plane F d → RS97Encoding F d r) :
    eventProb (fun pq : RS97Plane F d × RS97Plane F d => A pq.1 = A pq.2) -
        eventProb (fun pq : RS97Plane F d × RS97Plane F d =>
          ¬ (pq.1 : AffPlane F d).intersectByLine (pq.2 : AffPlane F d)) ≤
      rs97PlaneExtensionSameLabelProb A := by
  unfold rs97PlaneExtensionSameLabelProb
  exact conditionalEventProb_ge_eventProb_sub_not_space
    (fun pq : RS97Plane F d × RS97Plane F d =>
      (pq.1 : AffPlane F d).intersectByLine (pq.2 : AffPlane F d))
    (fun pq : RS97Plane F d × RS97Plane F d => A pq.1 = A pq.2)

omit [DecidableEq F] in
theorem rs97PlaneGloballyConsistentAtLeast_of_eventProb_sameLabel_sub_not_intersect
    {d r : ℕ} {T : RS97Plane F d → MvPolynomial (Fin 2) F} {eta : ℝ}
    (A : RS97Plane F d → RS97Encoding F d r)
    (hA : ∀ p : RS97Plane F d, p.restrictsTo T (A p))
    (heta :
      eta ≤ eventProb (fun pq : RS97Plane F d × RS97Plane F d => A pq.1 = A pq.2) -
        eventProb (fun pq : RS97Plane F d × RS97Plane F d =>
          ¬ (pq.1 : AffPlane F d).intersectByLine (pq.2 : AffPlane F d))) :
    rs97PlaneGloballyConsistentAtLeast (r := r) T eta := by
  exact ⟨A, hA, heta.trans (rs97PlaneExtensionSameLabelProb_ge_eventProb_sub_not_intersect A)⟩

theorem rs97PlaneGloballyConsistentAtLeast_of_basic_globalConsistentAtLeast {d r : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {eta etaAll : ℝ}
    (hall : IsGloballyConsistentAtLeast (rs97PlaneTaggedTable T) (RS97Encoding F d r)
      (fun p g => p.restrictsTo T g) etaAll)
    (heta : eta ≤ etaAll -
      eventProb (fun pq : RS97Plane F d × RS97Plane F d =>
        ¬ (pq.1 : AffPlane F d).intersectByLine (pq.2 : AffPlane F d))) :
    rs97PlaneGloballyConsistentAtLeast (r := r) T eta := by
  rcases hall with ⟨A, hA, hsame⟩
  have hsameEvent :
      ((Finset.univ.filter
          (fun pq : RS97Plane F d × RS97Plane F d => A pq.1 = A pq.2)).card : ℝ) /
          ((Fintype.card (RS97Plane F d) : ℝ) ^ 2) =
        eventProb (fun pq : RS97Plane F d × RS97Plane F d => A pq.1 = A pq.2) := by
    rw [← edgeProb_eq_eventProb (fun p q : RS97Plane F d => A p = A q)]
    unfold edgeProb
    simp
  rw [hsameEvent] at hsame
  have htarget :
      eta ≤ eventProb (fun pq : RS97Plane F d × RS97Plane F d => A pq.1 = A pq.2) -
        eventProb (fun pq : RS97Plane F d × RS97Plane F d =>
          ¬ (pq.1 : AffPlane F d).intersectByLine (pq.2 : AffPlane F d)) := by
    nlinarith
  exact rs97PlaneGloballyConsistentAtLeast_of_eventProb_sameLabel_sub_not_intersect A hA htarget

omit [Fintype F] [DecidableEq F] in
theorem rs97PlanePairAccepts_of_extension_same {d r : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F}
    {A : RS97Plane F d → RS97Encoding F d r}
    (hA : ∀ p : RS97Plane F d, p.restrictsTo T (A p))
    {p q : RS97Plane F d}
    (hline : (p : AffPlane F d).intersectByLine (q : AffPlane F d))
    (hsame : A p = A q) :
    rs97PlanePairAccepts T (p, q) := by
  refine rs97PlanePairAccepts_of_common_encoding hline (hA p) ?_
  rw [hsame]
  exact hA q

omit [DecidableEq F] in
/--
A genuine globally-consistent extension is pairwise-consistent on the sampled
`S₂` plane-pair space.
-/
theorem rs97PlanePairAcceptProb_ge_of_globallyConsistentAtLeast {d r : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F} {eta : ℝ}
    (hT : rs97PlaneGloballyConsistentAtLeast (r := r) T eta) :
    eta ≤ rs97PlanePairAcceptProb T := by
  rcases hT with ⟨A, hA, heta⟩
  refine heta.trans ?_
  unfold rs97PlaneExtensionSameLabelProb rs97PlanePairAcceptProb
  refine conditionalEventProb_mono_on ?_
  intro pq hspace hsame
  exact rs97PlanePairAccepts_of_extension_same hA hspace hsame

omit [DecidableEq F] in
/--
Every low-degree genuine-plane table has a zero-threshold `[T,e]` extension:
choose, for each genuine plane, the single-plane ambient extension proved above.
-/
theorem rs97PlaneGloballyConsistentAtLeast_zero_of_degreeLE {d r : ℕ}
    {T : RS97Plane F d → MvPolynomial (Fin 2) F}
    (hTdeg : RS97PlaneTableDegreeLE T r) :
    rs97PlaneGloballyConsistentAtLeast (r := r) T 0 := by
  classical
  choose A hA using fun p : RS97Plane F d => RS97Plane.exists_restrictsTo hTdeg p
  refine ⟨A, hA, ?_⟩
  exact conditionalEventProb_nonneg _ _

omit [Fintype F] [DecidableEq F] in
/--
If both plane-table entries agree with a point table on their common point set,
then the two plane entries agree on their intersection.  This is the pointwise
kernel of the paper's reduction from the plane-point test to the plane-vs-plane
test.
-/
theorem planesAgreeOnInter_of_pointTable_on_inter {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    {Tp Tq : MvPolynomial (Fin 2) F} {p q : AffPlane F d}
    (hp : ∀ x st, p.pointAt st = x → q.mem x →
      MvPolynomial.eval st Tp = Tpoint x)
    (hq : ∀ x su, q.pointAt su = x → p.mem x →
      MvPolynomial.eval su Tq = Tpoint x) :
    planesAgreeOnInter Tp Tq p q := by
  intro x st su hst hsu
  have hpval := hp x st hst ⟨su, hsu⟩
  have hqval := hq x su hsu ⟨st, hst⟩
  exact hpval.trans hqval.symm

omit [Fintype F] [DecidableEq F] in
/--
Pointwise agreement of both queried planes with the point table along their
intersection line makes the plane-vs-plane test accept that pair.
-/
theorem planePairAccepts_of_pointTable_on_inter {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {p q : AffPlane F d} {ℓ : AffLine F d}
    (hline : p.lineIntersection q ℓ)
    (hp : ∀ x st, p.pointAt st = x → q.mem x →
      MvPolynomial.eval st (Tplane p) = Tpoint x)
    (hq : ∀ x su, q.pointAt su = x → p.mem x →
      MvPolynomial.eval su (Tplane q) = Tpoint x) :
    planePairAccepts Tplane (p, q) :=
  ⟨ℓ, hline, planesAgreeOnInter_of_pointTable_on_inter Tpoint hp hq⟩

omit [Fintype F] [DecidableEq F] in
/-- A globally consistent table accepts every sampled plane pair. -/
theorem planePairAccepts_of_globallyConsistent {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (hT : globallyConsistent (r := r) T)
    {p q : AffPlane F d} (hline : p.intersectByLine q) :
    planePairAccepts T (p, q) := by
  rcases hT with ⟨g, hg⟩
  obtain ⟨ℓ, hℓ⟩ := hline
  exact ⟨ℓ, hℓ, planesAgreeOnInter_of_common_encoding T p q g (hg p) (hg q)⟩

/-- Acceptance probability of the RS97 new low-degree test. -/
def planePairAcceptProb {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) : ℝ :=
  conditionalEventProb
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (planePairAccepts T)

omit [DecidableEq F] in
/--
The concrete consistency graph has default edges outside the sampled
line-intersection space, so its edge density lower-bounds the conditional
plane-vs-plane acceptance probability.
-/
theorem planePairAcceptProb_le_edgeProb_planePairGraphEdge {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) :
    planePairAcceptProb T ≤ edgeProb (planePairGraphEdge T) := by
  unfold planePairAcceptProb
  have hcond :=
    conditionalEventProb_le_eventProb_not_space_or_event
      (space := fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
      (event := planePairAccepts T)
  refine hcond.trans ?_
  rw [edgeProb_eq_eventProb]
  refine Probability.eventProb_mono ?_
  intro pq hpq
  rcases hpq with hnot | haccept
  · exact planePairGraphEdge_of_not_intersectByLine hnot
  · exact planePairGraphEdge_of_planePairAccepts haccept

/-! ### Concrete incidence graph for the Lemma 2 assembly -/

/--
The abstract Lemma 2 graph stores only one table value per plane.  For the
concrete plane-pair graph we tag each bivariate polynomial with its ambient
plane, so line agreement can talk about the two geometric planes as well as the
two table values.
-/
abbrev PlaneTaggedPoly (F : Type*) [Field F] (d : ℕ) :=
  AffPlane F d × MvPolynomial (Fin 2) F

/-- The concrete plane table as a tagged table for the abstract graph API. -/
def planeTaggedTable {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) :
    ConsistencyTable (AffPlane F d) (PlaneTaggedPoly F d) :=
  fun p => (p, T p)

/--
The line-agreement predicate used by the abstract graph: for tagged plane
values it is exactly agreement on the geometric intersection.  The explicit
line argument is the witness carried by `Pairwise`.
-/
def planeTaggedAgreeLine {d : ℕ} :
    AgreeOnLine (AffLine F d) (PlaneTaggedPoly F d) :=
  fun _ P Q => planesAgreeOnInter P.2 Q.2 P.1 Q.1

/--
The concrete incidence structure for raw affine plane charts.  Its pairwise
relation is definitionally the Raz-Safra plane-pair graph once the table is
tagged by ambient plane.
-/
def planePairIncidenceStructure {d : ℕ} :
    IncidenceStructure (AffLine F d) (AffPlane F d) where
  LineInPlane := fun _ _ => False
  Intersect := fun p q ℓ => p.lineIntersection q ℓ
  Parallel := fun p q => ¬ p.intersectByLine q
  parallel_symm := by
    intro p q hp hq
    exact hp (AffPlane.intersectByLine_symm hq)
  intersect_symm := by
    intro p q ℓ hℓ
    exact AffPlane.lineIntersection_symm hℓ
  intersect_of_common := by
    intro _ _ _ _ hline _
    exact False.elim hline
  intersect_or_parallel := by
    intro p q _
    by_cases h : p.intersectByLine q
    · exact Or.inl h
    · exact Or.inr h

omit [Fintype F] [DecidableEq F] in
theorem planeTaggedAgreeLine_symm {d : ℕ} :
    ∀ ℓ (P Q : PlaneTaggedPoly F d),
      planeTaggedAgreeLine (F := F) ℓ P Q →
      planeTaggedAgreeLine (F := F) ℓ Q P := by
  intro _ P Q h
  exact planesAgreeOnInter_symm h

omit [Fintype F] [DecidableEq F] in
theorem planeTagged_consistencyGraph_iff_planePairGraphEdge {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (p q : AffPlane F d) :
    consistencyGraph (planePairIncidenceStructure (F := F) (d := d))
      (planeTaggedAgreeLine (F := F) (d := d)) (planeTaggedTable T) p q ↔
      planePairGraphEdge T p q := by
  rfl

omit [Fintype F] [DecidableEq F] in
theorem planeTagged_consistencyGraph_eq_planePairGraphEdge {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) :
    consistencyGraph (planePairIncidenceStructure (F := F) (d := d))
      (planeTaggedAgreeLine (F := F) (d := d)) (planeTaggedTable T) =
      planePairGraphEdge T := by
  funext p q
  exact propext (planeTagged_consistencyGraph_iff_planePairGraphEdge T p q)

omit [DecidableEq F] in
theorem isPairwiseConsistentAtLeast_planeTagged_of_planePairAcceptProb {d : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hpw : gamma ≤ planePairAcceptProb T) :
    IsPairwiseConsistentAtLeast
      (planePairIncidenceStructure (F := F) (d := d))
      (planeTaggedAgreeLine (F := F) (d := d)) (planeTaggedTable T) gamma := by
  unfold IsPairwiseConsistentAtLeast
  rw [planeTagged_consistencyGraph_eq_planePairGraphEdge]
  exact hpw.trans (planePairAcceptProb_le_edgeProb_planePairGraphEdge T)

/-- Fraction of planes on which an encoding agrees with the table. -/
def encodingSupportFraction {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r) : ℝ :=
  eventProb (fun p : AffPlane F d => g.restrictsTo T p)

/-- RS97 `T`-permissible encodings: support at least `delta` of the plane table. -/
def TPermissible {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) : Prop :=
  delta ≤ encodingSupportFraction T g

/-- A plane pair belongs to the support of some `T`-permissible encoding. -/
def supportedByPermissible {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (p q : AffPlane F d) : Prop :=
  ∃ g : RS97Encoding F d r,
    TPermissible T delta g ∧ g.restrictsTo T p ∧ g.restrictsTo T q

omit [DecidableEq F] in
theorem TPermissible.mono {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {delta delta' : ℝ}
    {g : RS97Encoding F d r} (hdelta : delta' ≤ delta)
    (hg : TPermissible T delta g) :
    TPermissible T delta' g :=
  hdelta.trans hg

omit [DecidableEq F] in
theorem supportedByPermissible_mono {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {delta delta' : ℝ}
    {p q : AffPlane F d} (hdelta : delta' ≤ delta)
    (h : supportedByPermissible (r := r) T delta p q) :
    supportedByPermissible (r := r) T delta' p q := by
  rcases h with ⟨g, hg, hp, hq⟩
  exact ⟨g, hg.mono hdelta, hp, hq⟩

omit [DecidableEq F] in
theorem TPermissible.zero {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r) :
    TPermissible T 0 g := by
  unfold TPermissible encodingSupportFraction
  exact Probability.eventProb_nonneg _

omit [DecidableEq F] in
theorem supportedByPermissible_zero_of_globallyConsistent {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (hT : globallyConsistent (r := r) T) (p q : AffPlane F d) :
    supportedByPermissible (r := r) T 0 p q := by
  rcases hT with ⟨g, hg⟩
  exact ⟨g, TPermissible.zero T g, hg p, hg q⟩

omit [DecidableEq F] in
/-- A plane pair supported by one global encoding accepts whenever it is sampled. -/
theorem planePairAccepts_of_supportedByPermissible {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {p q : AffPlane F d}
    (hline : p.intersectByLine q)
    (hsupport : supportedByPermissible (r := r) T delta p q) :
    planePairAccepts T (p, q) := by
  rcases hsupport with ⟨g, _hperm, hp, hq⟩
  obtain ⟨ℓ, hℓ⟩ := hline
  exact ⟨ℓ, hℓ, planesAgreeOnInter_of_common_encoding T p q g hp hq⟩

/-- Fraction of accepting plane pairs not explained by any permissible encoding. -/
def impermissibleAcceptProb {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  conditionalEventProb
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun pq : AffPlane F d × AffPlane F d =>
      planePairAccepts T pq ∧ ¬ supportedByPermissible (r := r) T delta pq.1 pq.2)

/-- Fraction of sampled plane pairs explained by a common `T`-permissible encoding. -/
def permissibleSupportProb {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  conditionalEventProb
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun pq : AffPlane F d × AffPlane F d =>
      supportedByPermissible (r := r) T delta pq.1 pq.2)

/-- Accepting sampled pairs on which an extension labels the two planes differently. -/
def extensionAcceptDiffProb {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (A : AffPlane F d → RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun pq : AffPlane F d × AffPlane F d =>
      planePairAccepts T pq ∧ A pq.1 ≠ A pq.2)

/-- Same-label sampled pairs whose common extension label is still not `T`-permissible. -/
def extensionSmallLabelPairProb {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (A : AffPlane F d → RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun pq : AffPlane F d × AffPlane F d =>
      A pq.1 = A pq.2 ∧ ¬ TPermissible T delta (A pq.1))

/-- Same-label probability of a `[T,e]` extension on the RS97 plane-pair sampler. -/
def extensionSameLabelProb {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2)

omit [DecidableEq F] in
/--
Conditioning the all-pairs same-label event on the RS97 line-intersection
sample space loses at most the mass of non-sampled plane pairs.
-/
theorem extensionSameLabelProb_ge_eventProb_sub_not_intersect {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) :
    eventProb (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2) -
        eventProb (fun pq : AffPlane F d × AffPlane F d => ¬ pq.1.intersectByLine pq.2) ≤
      extensionSameLabelProb A := by
  unfold extensionSameLabelProb
  exact conditionalEventProb_ge_eventProb_sub_not_space
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2)

/-- Probability that both sampled planes carry one fixed extension label. -/
def extensionLabelPairProb {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (g : RS97Encoding F d r) : ℝ :=
  conditionalEventProb
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun pq : AffPlane F d × AffPlane F d => A pq.1 = g ∧ A pq.2 = g)

/-- Total sampled-pair mass for a selected family of extension labels. -/
def extensionLabelPairMass {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop) :
    ℝ := by
  classical
  exact ∑ g : RS97Encoding F d r, if Bad g then extensionLabelPairProb A g else 0

/-- Fraction of planes assigned a fixed global encoding by an extension. -/
def extensionLabelClassFraction {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (g : RS97Encoding F d r) : ℝ :=
  eventProb (fun p : AffPlane F d => A p = g)

/-- Collision mass of an extension after restricting to a chosen set of labels. -/
def extensionLabelCollisionMass {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop) :
    ℝ := by
  classical
  exact
    ∑ g : RS97Encoding F d r,
      if Bad g then
        extensionLabelClassFraction A g * extensionLabelClassFraction A g
      else
        0

/--
The finite-geometric sampler collision estimate needed in the limited-pluralism
step: same-label collisions under the RS97 line-intersecting plane-pair sampler
are dominated by the squared uniform masses of the label classes.
-/
def extensionLabelCollisionDominated {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) : Prop :=
  ∀ Bad : RS97Encoding F d r → Prop,
    conditionalEventProb
      (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
      (fun pq : AffPlane F d × AffPlane F d =>
        A pq.1 = A pq.2 ∧ Bad (A pq.1)) ≤
      extensionLabelCollisionMass A Bad

omit [DecidableEq F] in
theorem extensionLabelClassFraction_nonneg {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (g : RS97Encoding F d r) :
    0 ≤ extensionLabelClassFraction A g := by
  unfold extensionLabelClassFraction
  exact Probability.eventProb_nonneg _

omit [DecidableEq F] in
theorem extensionLabelPairProb_nonneg {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (g : RS97Encoding F d r) :
    0 ≤ extensionLabelPairProb A g := by
  unfold extensionLabelPairProb
  exact conditionalEventProb_nonneg _ _

omit [DecidableEq F] in
theorem extensionLabelPairProb_le_sameLabelProb {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (g : RS97Encoding F d r) :
    extensionLabelPairProb A g ≤ extensionSameLabelProb A := by
  unfold extensionLabelPairProb extensionSameLabelProb
  refine conditionalEventProb_mono ?_
  intro pq hpq
  rw [hpq.1, hpq.2]

omit [DecidableEq F] in
theorem extensionSameBadLabelPairProb_eq_labelPairMass {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop) :
    conditionalEventProb
      (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
      (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2 ∧ Bad (A pq.1)) =
      extensionLabelPairMass A Bad := by
  classical
  let space : AffPlane F d × AffPlane F d → Prop :=
    fun pq => pq.1.intersectByLine pq.2
  let byLabel : RS97Encoding F d r → AffPlane F d × AffPlane F d → Prop :=
    fun g pq => A pq.1 = g ∧ A pq.2 = g ∧ Bad g
  have hsame :
      (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2 ∧ Bad (A pq.1)) =
        fun pq : AffPlane F d × AffPlane F d =>
          ∃ g : RS97Encoding F d r, byLabel g pq := by
    funext pq
    apply propext
    constructor
    · intro hpq
      exact ⟨A pq.1, rfl, hpq.1.symm, hpq.2⟩
    · rintro ⟨g, hp, hq, hBad⟩
      constructor
      · rw [hp, hq]
      · rwa [hp]
  rw [hsame]
  rw [conditionalEventProb_exists_eq_sum_of_unique space byLabel]
  · unfold extensionLabelPairMass
    apply Finset.sum_congr rfl
    intro g _hg
    by_cases hBad : Bad g
    · simp [hBad, byLabel, extensionLabelPairProb, space]
    · have hzero : conditionalEventProb space (byLabel g) = 0 := by
        refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
        intro pq _ hpq
        exact hBad hpq.2.2
      simp [hBad, hzero]
  · intro pq _hspace g h hg hh
    exact hg.1.symm.trans hh.1

omit [DecidableEq F] in
theorem extensionSmallLabelPairProb_eq_labelPairMass {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (A : AffPlane F d → RS97Encoding F d r) :
    extensionSmallLabelPairProb T delta A =
      extensionLabelPairMass A (fun g => ¬ TPermissible T delta g) := by
  simpa [extensionSmallLabelPairProb] using
    extensionSameBadLabelPairProb_eq_labelPairMass A
      (fun g : RS97Encoding F d r => ¬ TPermissible T delta g)

omit [DecidableEq F] in
theorem extensionSameLabelProb_eq_sum_labelPairProb {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) :
    extensionSameLabelProb A = ∑ g : RS97Encoding F d r, extensionLabelPairProb A g := by
  classical
  unfold extensionSameLabelProb extensionLabelPairProb
  have hsame :
      (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2) =
        fun pq : AffPlane F d × AffPlane F d =>
          ∃ g : RS97Encoding F d r, A pq.1 = g ∧ A pq.2 = g := by
    funext pq
    apply propext
    constructor
    · intro h
      exact ⟨A pq.1, rfl, h.symm⟩
    · rintro ⟨g, hp, hq⟩
      rw [hp, hq]
  rw [hsame]
  exact conditionalEventProb_exists_eq_sum_of_unique
    (fun pq : AffPlane F d × AffPlane F d => pq.1.intersectByLine pq.2)
    (fun g pq => A pq.1 = g ∧ A pq.2 = g)
    (by
      intro pq _hspace g h hg hh
      exact hg.1.symm.trans hh.1)

omit [DecidableEq F] in
theorem impermissibleAcceptProb_le_planePairAcceptProb {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    impermissibleAcceptProb (r := r) T delta ≤ planePairAcceptProb T :=
  conditionalEventProb_mono (fun _ h => h.1)

omit [DecidableEq F] in
theorem permissibleSupportProb_le_planePairAcceptProb {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    permissibleSupportProb (r := r) T delta ≤ planePairAcceptProb T := by
  unfold permissibleSupportProb planePairAcceptProb
  refine conditionalEventProb_mono_on ?_
  intro pq hline hsupport
  exact planePairAccepts_of_supportedByPermissible hline hsupport

omit [DecidableEq F] in
theorem impermissibleAcceptProb_add_permissibleSupportProb_eq_planePairAcceptProb
    {d r : ℕ} (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    impermissibleAcceptProb (r := r) T delta + permissibleSupportProb (r := r) T delta =
      planePairAcceptProb T := by
  unfold impermissibleAcceptProb permissibleSupportProb planePairAcceptProb
  exact conditionalEventProb_and_not_add_eq_of_imp (fun pq hline hsupport =>
    planePairAccepts_of_supportedByPermissible hline hsupport)

omit [DecidableEq F] in
theorem planePairAcceptProb_sub_permissibleSupportProb_eq_impermissibleAcceptProb
    {d r : ℕ} (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    planePairAcceptProb T - permissibleSupportProb (r := r) T delta =
      impermissibleAcceptProb (r := r) T delta := by
  have hsplit :=
    impermissibleAcceptProb_add_permissibleSupportProb_eq_planePairAcceptProb
      (T := T) (r := r) delta
  linarith

omit [DecidableEq F] in
theorem impermissibleAcceptProb_mono_delta {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) {delta delta' : ℝ}
    (hdelta : delta ≤ delta') :
    impermissibleAcceptProb (r := r) T delta ≤
      impermissibleAcceptProb (r := r) T delta' := by
  refine conditionalEventProb_mono ?_
  intro pq hpq
  exact ⟨hpq.1, fun hsupport' =>
    hpq.2 (supportedByPermissible_mono (r := r) hdelta hsupport')⟩

omit [DecidableEq F] in
theorem impermissibleAcceptProb_eq_zero_of_globallyConsistent {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (hT : globallyConsistent (r := r) T) :
    impermissibleAcceptProb (r := r) T 0 = 0 := by
  unfold impermissibleAcceptProb
  refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
  intro pq _ hpq
  exact hpq.2 (supportedByPermissible_zero_of_globallyConsistent hT pq.1 pq.2)

omit [DecidableEq F] in
theorem planePairAcceptProb_le_impermissibleAcceptProb_of_no_permissible {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    (hno : ¬ ∃ g : RS97Encoding F d r, delta ≤ encodingSupportFraction T g) :
    planePairAcceptProb T ≤ impermissibleAcceptProb (r := r) T delta := by
  unfold planePairAcceptProb impermissibleAcceptProb
  refine conditionalEventProb_mono ?_
  intro pq hpq
  exact ⟨hpq, fun hsupport => by
    rcases hsupport with ⟨g, hg, _hp, _hq⟩
    exact hno ⟨g, hg⟩⟩

omit [DecidableEq F] in
theorem exists_encodingSupportFraction_ge_of_accept_gt_impermissible_bound {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {C B gamma : ℝ}
    (hC : 0 < C) (hB : 0 ≤ B)
    (hbound : ∀ {delta : ℝ}, 0 ≤ delta →
      impermissibleAcceptProb (r := r) T delta ≤ C * (B + delta))
    (hthreshold : (2 * C) * B < gamma)
    (haccept : gamma < planePairAcceptProb T) :
    ∃ g : RS97Encoding F d r, gamma / (2 * C) ≤ encodingSupportFraction T g := by
  classical
  by_contra hno
  have hgamma_pos : 0 < gamma := by
    have hleft_nonneg : 0 ≤ (2 * C) * B := by nlinarith [hC, hB]
    exact lt_of_le_of_lt hleft_nonneg hthreshold
  have hdelta_nonneg : 0 ≤ gamma / (2 * C) := by
    apply div_nonneg
    · exact le_of_lt hgamma_pos
    · nlinarith [hC]
  have haccept_le_imp :
      planePairAcceptProb T ≤ impermissibleAcceptProb (r := r) T (gamma / (2 * C)) :=
    planePairAcceptProb_le_impermissibleAcceptProb_of_no_permissible hno
  have hle : planePairAcceptProb T ≤ C * (B + gamma / (2 * C)) :=
    haccept_le_imp.trans (hbound hdelta_nonneg)
  have hbound_lt : C * (B + gamma / (2 * C)) < gamma := by
    have hCne : C ≠ 0 := ne_of_gt hC
    have hdelta_eq : C * (gamma / (2 * C)) = gamma / 2 := by
      field_simp [hCne]
    nlinarith [hthreshold, hdelta_eq]
  nlinarith [haccept, hle, hbound_lt]

omit [Fintype F] [DecidableEq F] in
theorem planePairAccepts_of_extension_same {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {A : AffPlane F d → RS97Encoding F d r}
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p)
    {p q : AffPlane F d} (hline : p.intersectByLine q) (hsame : A p = A q) :
    planePairAccepts T (p, q) := by
  obtain ⟨ℓ, hℓ⟩ := hline
  refine ⟨ℓ, hℓ, ?_⟩
  refine planesAgreeOnInter_of_common_encoding T p q (A p) (hA p) ?_
  rw [hsame]
  exact hA q

omit [DecidableEq F] in
theorem impermissibleAccepts_imp_extension_diff_or_small_label {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {A : AffPlane F d → RS97Encoding F d r}
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p)
    {pq : AffPlane F d × AffPlane F d}
    (hpq : planePairAccepts T pq ∧
      ¬ supportedByPermissible (r := r) T delta pq.1 pq.2) :
    (planePairAccepts T pq ∧ A pq.1 ≠ A pq.2) ∨
      (A pq.1 = A pq.2 ∧ ¬ TPermissible T delta (A pq.1)) := by
  by_cases hsame : A pq.1 = A pq.2
  · by_cases hperm : TPermissible T delta (A pq.1)
    · exfalso
      exact hpq.2 ⟨A pq.1, hperm, hA pq.1, by
        rw [hsame]
        exact hA pq.2⟩
    · exact Or.inr ⟨hsame, hperm⟩
  · exact Or.inl ⟨hpq.1, hsame⟩

omit [DecidableEq F] in
theorem impermissibleAcceptProb_le_extension_diff_add_small_label {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p) :
    impermissibleAcceptProb (r := r) T delta ≤
      extensionAcceptDiffProb T A + extensionSmallLabelPairProb T delta A := by
  unfold impermissibleAcceptProb extensionAcceptDiffProb extensionSmallLabelPairProb
  refine (conditionalEventProb_mono
    (event' := fun pq : AffPlane F d × AffPlane F d =>
      (planePairAccepts T pq ∧ A pq.1 ≠ A pq.2) ∨
        (A pq.1 = A pq.2 ∧ ¬ TPermissible T delta (A pq.1))) ?_).trans ?_
  · intro pq hpq
    exact impermissibleAccepts_imp_extension_diff_or_small_label hA hpq
  · exact conditionalEventProb_or_le _ _ _

omit [DecidableEq F] in
theorem extensionSmallLabelPairProb_eq_zero_of_all_permissible {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) {delta : ℝ}
    (A : AffPlane F d → RS97Encoding F d r)
    (hperm : ∀ p : AffPlane F d, TPermissible T delta (A p)) :
    extensionSmallLabelPairProb T delta A = 0 := by
  unfold extensionSmallLabelPairProb
  refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
  intro pq _ hpq
  exact hpq.2 (hperm pq.1)

omit [DecidableEq F] in
theorem impermissibleAcceptProb_le_extension_diff_of_all_permissible {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) {delta : ℝ}
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p)
    (hperm : ∀ p : AffPlane F d, TPermissible T delta (A p)) :
    impermissibleAcceptProb (r := r) T delta ≤ extensionAcceptDiffProb T A := by
  have hdecomp := impermissibleAcceptProb_le_extension_diff_add_small_label T delta A hA
  rw [extensionSmallLabelPairProb_eq_zero_of_all_permissible T A hperm] at hdecomp
  simpa using hdecomp

omit [DecidableEq F] in
theorem extensionAcceptDiffProb_add_sameLabelProb_eq_planePairAcceptProb {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p) :
    extensionAcceptDiffProb T A + extensionSameLabelProb A = planePairAcceptProb T := by
  unfold extensionAcceptDiffProb extensionSameLabelProb planePairAcceptProb
  refine conditionalEventProb_and_not_add_eq_of_imp ?_
  intro pq hspace hsame
  exact planePairAccepts_of_extension_same hA hspace hsame

omit [DecidableEq F] in
theorem extensionAcceptDiffProb_le_of_sameLabelProb_ge_sub {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    {A : AffPlane F d → RS97Encoding F d r} {epsilon : ℝ}
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p)
    (hsame : planePairAcceptProb T - epsilon ≤ extensionSameLabelProb A) :
    extensionAcceptDiffProb T A ≤ epsilon := by
  have hsum := extensionAcceptDiffProb_add_sameLabelProb_eq_planePairAcceptProb A hA
  nlinarith

omit [DecidableEq F] in
theorem extensionLabelClassFraction_le_support {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (A : AffPlane F d → RS97Encoding F d r) (g : RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p) :
    extensionLabelClassFraction A g ≤ encodingSupportFraction T g := by
  unfold extensionLabelClassFraction encodingSupportFraction
  exact Probability.eventProb_mono (fun p hp => by
    rw [← hp]
    exact hA p)

omit [DecidableEq F] in
theorem extensionLabelClassFraction_lt_of_not_permissible {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (A : AffPlane F d → RS97Encoding F d r) (g : RS97Encoding F d r) {delta : ℝ}
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p)
    (hnot : ¬ TPermissible T delta g) :
    extensionLabelClassFraction A g < delta := by
  have hle := extensionLabelClassFraction_le_support A g hA
  unfold TPermissible at hnot
  exact hle.trans_lt (lt_of_not_ge hnot)

theorem sum_extensionLabelClassFraction_eq_one {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) :
    (∑ g : RS97Encoding F d r, extensionLabelClassFraction A g) = 1 := by
  unfold extensionLabelClassFraction
  exact Probability.sum_eventProb_eq_one_of_unique A

omit [DecidableEq F] in
theorem extensionLabelCollisionMass_le_of_small {d r : ℕ}
    (A : AffPlane F d → RS97Encoding F d r) (Bad : RS97Encoding F d r → Prop)
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (hsmall : ∀ g : RS97Encoding F d r, Bad g → extensionLabelClassFraction A g < delta) :
    extensionLabelCollisionMass A Bad ≤ delta := by
  classical
  unfold extensionLabelCollisionMass
  calc
    (∑ g : RS97Encoding F d r,
        if Bad g then
          extensionLabelClassFraction A g * extensionLabelClassFraction A g
        else
          0)
        ≤ ∑ g : RS97Encoding F d r, delta * extensionLabelClassFraction A g := by
          refine Finset.sum_le_sum ?_
          intro g _hg
          by_cases hBad : Bad g
          · simp [hBad]
            have hmass_nonneg := extensionLabelClassFraction_nonneg A g
            have hmass_le : extensionLabelClassFraction A g ≤ delta :=
              le_of_lt (hsmall g hBad)
            nlinarith
          · simp [hBad]
            exact mul_nonneg hdelta (extensionLabelClassFraction_nonneg A g)
    _ = delta * ∑ g : RS97Encoding F d r, extensionLabelClassFraction A g := by
      rw [Finset.mul_sum]
    _ = delta := by
      rw [sum_extensionLabelClassFraction_eq_one A]
      ring

omit [DecidableEq F] in
theorem extensionSmallLabelPairProb_le_of_collisionDominated {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) {delta : ℝ}
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p)
    (hdelta : 0 ≤ delta) (hcollision : extensionLabelCollisionDominated A) :
    extensionSmallLabelPairProb T delta A ≤ delta := by
  classical
  have hsmall :
      ∀ g : RS97Encoding F d r,
        (¬ TPermissible T delta g) → extensionLabelClassFraction A g < delta := by
    intro g hnot
    exact extensionLabelClassFraction_lt_of_not_permissible A g hA hnot
  calc
    extensionSmallLabelPairProb T delta A
        ≤ extensionLabelCollisionMass A (fun g => ¬ TPermissible T delta g) := by
          simpa [extensionSmallLabelPairProb, extensionLabelCollisionDominated] using
            hcollision (fun g => ¬ TPermissible T delta g)
    _ ≤ delta :=
      extensionLabelCollisionMass_le_of_small A
        (fun g => ¬ TPermissible T delta g) hdelta hsmall

omit [DecidableEq F] in
/--
Small labels have at most `delta` mass under the independent ordered-pair
sampler.  This is the finite graph counting behind RS97's "ignore small
cliques" step; comparing the line-intersecting plane-pair sampler to this
independent-pair bound is a separate estimate.
-/
theorem eventProb_extension_same_nonpermissible_le_delta {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p) (hdelta : 0 ≤ delta) :
    eventProb (fun pq : AffPlane F d × AffPlane F d =>
      A pq.1 = A pq.2 ∧ ¬ TPermissible T delta (A pq.1)) ≤ delta := by
  classical
  have hsmall :=
    PCP.Graph.eventProb_sameNonlargePart_le
      (V := AffPlane F d) (ι := RS97Encoding F d r) A hdelta
  refine (Probability.eventProb_mono ?_).trans hsmall
  intro pq hpq
  refine ⟨hpq.1, ?_⟩
  simpa [PCP.Graph.partMass, extensionLabelClassFraction] using
    extensionLabelClassFraction_lt_of_not_permissible A (A pq.1) hA hpq.2

theorem one_le_sum_encodingSupportFraction_of_extension {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p) :
    1 ≤ ∑ g : RS97Encoding F d r, encodingSupportFraction T g := by
  rw [← sum_extensionLabelClassFraction_eq_one A]
  exact Finset.sum_le_sum fun g _ => extensionLabelClassFraction_le_support A g hA

/-- A `[T, e]` extension with at least `eta` same-label probability on RS97's
line-intersecting plane-pair sample space. -/
def globallyConsistentAtLeast {d r : ℕ}
    (T : AffPlane F d → MvPolynomial (Fin 2) F) (eta : ℝ) : Prop :=
  ∃ A : AffPlane F d → RS97Encoding F d r,
    (∀ p : AffPlane F d, (A p).restrictsTo T p) ∧
    eta ≤ extensionSameLabelProb A

omit [DecidableEq F] in
/--
An all-ordered-pairs extension lower bound yields the paper's conditional
global-consistency statement after paying the explicit non-intersection loss.
-/
theorem globallyConsistentAtLeast_of_eventProb_sameLabel_sub_not_intersect {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {eta : ℝ}
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo T p)
    (heta :
      eta ≤ eventProb (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2) -
        eventProb (fun pq : AffPlane F d × AffPlane F d => ¬ pq.1.intersectByLine pq.2)) :
    globallyConsistentAtLeast (r := r) T eta := by
  exact ⟨A, hA, heta.trans (extensionSameLabelProb_ge_eventProb_sub_not_intersect A)⟩

/--
Transfer the abstract RS97 all-ordered-pairs global-consistency conclusion to the
paper's conditional line-intersection sampler, keeping the non-intersection
loss explicit.
-/
theorem globallyConsistentAtLeast_of_basic_globalConsistentAtLeast {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {eta etaAll : ℝ}
    (hall : IsGloballyConsistentAtLeast T (RS97Encoding F d r)
      (RS97Encoding.restrictsTo T) etaAll)
    (heta : eta ≤ etaAll -
      eventProb (fun pq : AffPlane F d × AffPlane F d => ¬ pq.1.intersectByLine pq.2)) :
    globallyConsistentAtLeast (r := r) T eta := by
  rcases hall with ⟨A, hA, hsame⟩
  have hsameEvent :
      ((Finset.univ.filter
          (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2)).card : ℝ) /
          ((Fintype.card (AffPlane F d) : ℝ) ^ 2) =
        eventProb (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2) := by
    rw [← edgeProb_eq_eventProb (fun p q : AffPlane F d => A p = A q)]
    unfold edgeProb
    simp
  rw [hsameEvent] at hsame
  have htarget :
      eta ≤ eventProb (fun pq : AffPlane F d × AffPlane F d => A pq.1 = A pq.2) -
        eventProb (fun pq : AffPlane F d × AffPlane F d => ¬ pq.1.intersectByLine pq.2) := by
    nlinarith
  exact globallyConsistentAtLeast_of_eventProb_sameLabel_sub_not_intersect A hA htarget

omit [DecidableEq F] in
/-- Exact global consistency gives a zero-threshold `[T,e]` extension. -/
theorem globallyConsistentAtLeast_zero_of_globallyConsistent {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F}
    (hT : globallyConsistent (r := r) T) :
    globallyConsistentAtLeast (r := r) T 0 := by
  rcases hT with ⟨g, hg⟩
  refine ⟨fun _ => g, hg, ?_⟩
  exact conditionalEventProb_nonneg _ _

omit [DecidableEq F] in
/-- A globally-consistent extension is pairwise-consistent on the test sample space. -/
theorem planePairAcceptProb_ge_of_globallyConsistentAtLeast {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {eta : ℝ}
    (hT : globallyConsistentAtLeast (r := r) T eta) :
    eta ≤ planePairAcceptProb T := by
  rcases hT with ⟨A, hA, heta⟩
  refine heta.trans ?_
  refine conditionalEventProb_mono_on ?_
  intro pq hspace hsame
  obtain ⟨ℓ, hℓ⟩ := hspace
  refine ⟨ℓ, hℓ, ?_⟩
  refine planesAgreeOnInter_of_common_encoding T pq.1 pq.2 (A pq.1) (hA pq.1) ?_
  rw [hsame]
  exact hA pq.2

omit [DecidableEq F] in
theorem exists_extensionAcceptDiffProb_le_of_globallyConsistentAtLeast {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {epsilon : ℝ}
    (hT : globallyConsistentAtLeast (r := r) T (planePairAcceptProb T - epsilon)) :
    ∃ A : AffPlane F d → RS97Encoding F d r,
      (∀ p : AffPlane F d, (A p).restrictsTo T p) ∧
      extensionAcceptDiffProb T A ≤ epsilon := by
  rcases hT with ⟨A, hA, hsame⟩
  exact ⟨A, hA, extensionAcceptDiffProb_le_of_sameLabelProb_ge_sub hA hsame⟩

omit [DecidableEq F] in
theorem exists_impermissibleAcceptProb_le_globalGap_add_smallLabel {d r : ℕ}
    {T : AffPlane F d → MvPolynomial (Fin 2) F} {delta epsilon : ℝ}
    (hT : globallyConsistentAtLeast (r := r) T (planePairAcceptProb T - epsilon)) :
    ∃ A : AffPlane F d → RS97Encoding F d r,
      (∀ p : AffPlane F d, (A p).restrictsTo T p) ∧
      impermissibleAcceptProb (r := r) T delta ≤
        epsilon + extensionSmallLabelPairProb T delta A := by
  rcases exists_extensionAcceptDiffProb_le_of_globallyConsistentAtLeast hT with
    ⟨A, hA, hdiff⟩
  have hdecomp := impermissibleAcceptProb_le_extension_diff_add_small_label T delta A hA
  refine ⟨A, hA, ?_⟩
  nlinarith

/-- Plane-point acceptance: the plane table agrees with the point table at the
sampled plane coordinate. -/
def planePointAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (sample : AffPlane F d × (Fin 2 → F)) : Prop :=
  MvPolynomial.eval sample.2 (Tplane sample.1) = Tpoint (sample.1.pointAt sample.2)

/-- Acceptance probability of the plane-point test. -/
def planePointAcceptProb {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) :
    ℝ :=
  eventProb (planePointAccepts Tpoint Tplane)

/-- Fraction of domain points where a point table agrees with an encoding. -/
def pointAgreementFraction {d r : ℕ}
    (Tpoint : (Fin d → F) → F) (g : RS97Encoding F d r) : ℝ :=
  eventProb
    (fun x : Fin d → F => Tpoint x = MvPolynomial.eval x
      (g : MvPolynomial (Fin d) F))

/--
Plane-point acceptance over the paper's genuine plane set `S₂`: sample a
geometric plane and then uniform coordinates in its chosen independent chart.
The chart is bijective onto the plane's points, so this is the paper sampler.
-/
def rs97PlaneSetPlanePointAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (sample : RS97PlaneSet F d × (Fin 2 → F)) : Prop :=
  MvPolynomial.eval sample.2 (Tplane sample.1) =
    Tpoint ((sample.1.chart : AffPlane F d).pointAt sample.2)

/-- Acceptance probability of the plane-point test over genuine paper planes. -/
def rs97PlaneSetPlanePointAcceptProb {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) : ℝ :=
  eventProb (rs97PlaneSetPlanePointAccepts Tpoint Tplane)

/-- The remaining randomness in a plane-point sample after the queried point is fixed. -/
abbrev PlanePointRest (F : Type*) (d : ℕ) :=
  (Fin d → F) × (Fin d → F) × (Fin 2 → F)

/-- Reconstruct a plane-point sample from its queried point and residual randomness. -/
def planePointSampleOfRest {d : ℕ}
    (x : Fin d → F) (rest : PlanePointRest F d) : AffPlane F d × (Fin 2 → F) :=
  ({ base := fun i => x i - rest.2.2 0 * rest.1 i - rest.2.2 1 * rest.2.1 i
     dir1 := rest.1
     dir2 := rest.2.1 }, rest.2.2)

omit [Fintype F] [DecidableEq F] in
@[simp] theorem planePointSampleOfRest_pointAt {d : ℕ}
    (x : Fin d → F) (rest : PlanePointRest F d) :
    (planePointSampleOfRest x rest).1.pointAt (planePointSampleOfRest x rest).2 = x := by
  ext i
  simp [planePointSampleOfRest, AffPlane.pointAt]
  ring

omit [Fintype F] [DecidableEq F] in
/--
The plane-point sampler is equivalent to first choosing the queried point
uniformly, then choosing the residual direction/coordinate randomness.
-/
def planePointSampleEquiv {d : ℕ} :
    AffPlane F d × (Fin 2 → F) ≃ (Fin d → F) × PlanePointRest F d where
  toFun sample :=
    (sample.1.pointAt sample.2, (sample.1.dir1, sample.1.dir2, sample.2))
  invFun sample := planePointSampleOfRest sample.1 sample.2
  left_inv := by
    intro sample
    rcases sample with ⟨p, st⟩
    cases p
    ext i
    · simp [planePointSampleOfRest, AffPlane.pointAt]
      ring_nf
    · simp [planePointSampleOfRest]
  right_inv := by
    intro sample
    rcases sample with ⟨x, dir1, dir2, st⟩
    ext i
    · simp [planePointSampleOfRest, AffPlane.pointAt]
      ring_nf
    · simp [planePointSampleOfRest]
    · simp [planePointSampleOfRest]
    · simp [planePointSampleOfRest]

omit [Field F] [Fintype F] [DecidableEq F] in
lemma eventProb_prod_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (Q : α → Prop) :
    eventProb (fun p : α × β => Q p.1) = eventProb Q := by
  classical
  unfold eventProb Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  have hβ : (0 : ℝ) < (Fintype.card β : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : ∀ a : α, (∑ _b : β, (if Q a then (1 : ℝ) else 0)) =
      (Fintype.card β : ℝ) * (if Q a then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hsum]
  rw [← Finset.mul_sum, Nat.cast_mul,
    mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ),
    mul_div_mul_left _ _ (ne_of_gt hβ)]

omit [DecidableEq F] in
/--
For a fixed nonzero direction, the residual randomness of a plane-point sample
through any query point spans that direction with probability at most `1 / |F|`.
-/
theorem eventProb_planePointRest_dir_mem_dirSpan_le_inv_card
    (x : Fin 3 → F) {v : Fin 3 → F} (hv : v ≠ 0) :
    eventProb (fun rest : PlanePointRest F 3 =>
      v ∈ (planePointSampleOfRest x rest).1.dirSpan) ≤
        1 / (Fintype.card F : ℝ) := by
  classical
  let e :=
    (Equiv.prodAssoc (Fin 3 → F) (Fin 3 → F) (Fin 2 → F)).symm
  have hreindex :
      eventProb (fun rest : PlanePointRest F 3 =>
        v ∈ (planePointSampleOfRest x rest).1.dirSpan) =
        eventProb (fun data : ((Fin 3 → F) × (Fin 3 → F)) × (Fin 2 → F) =>
          v ∈ Submodule.span F ({data.1.1, data.1.2} : Set (Fin 3 → F))) := by
    exact Probability.eventProb_equiv e
      (fun rest : PlanePointRest F 3 =>
        v ∈ (planePointSampleOfRest x rest).1.dirSpan)
      (fun data : ((Fin 3 → F) × (Fin 3 → F)) × (Fin 2 → F) =>
        v ∈ Submodule.span F ({data.1.1, data.1.2} : Set (Fin 3 → F)))
      (by
        intro rest
        simp [e, planePointSampleOfRest, AffPlane.dirSpan])
  rw [hreindex]
  have hdrop :
      eventProb (fun data : ((Fin 3 → F) × (Fin 3 → F)) × (Fin 2 → F) =>
        v ∈ Submodule.span F ({data.1.1, data.1.2} : Set (Fin 3 → F))) =
        eventProb (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
          v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F))) := by
    exact eventProb_prod_fst
      (β := Fin 2 → F)
      (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        v ∈ Submodule.span F ({dirs.1, dirs.2} : Set (Fin 3 → F)))
  rw [hdrop]
  exact eventProb_directionPair_dir_mem_span_le_inv_card (F := F) hv

omit [DecidableEq F] in
/--
For any fixed query point, the residual plane-point randomness produces a
dependent plane chart with probability at most `1 / |F|`.
-/
theorem eventProb_planePointRest_not_indep_le_inv_card (x : Fin 3 → F) :
    eventProb (fun rest : PlanePointRest F 3 =>
      ¬ (planePointSampleOfRest x rest).1.Indep) ≤
        1 / (Fintype.card F : ℝ) := by
  classical
  let e :=
    (Equiv.prodAssoc (Fin 3 → F) (Fin 3 → F) (Fin 2 → F)).symm
  have hreindex :
      eventProb (fun rest : PlanePointRest F 3 =>
        ¬ (planePointSampleOfRest x rest).1.Indep) =
        eventProb (fun data : ((Fin 3 → F) × (Fin 3 → F)) × (Fin 2 → F) =>
          ¬ DirectionPairIndep (F := F) data.1) := by
    exact Probability.eventProb_equiv e
      (fun rest : PlanePointRest F 3 =>
        ¬ (planePointSampleOfRest x rest).1.Indep)
      (fun data : ((Fin 3 → F) × (Fin 3 → F)) × (Fin 2 → F) =>
        ¬ DirectionPairIndep (F := F) data.1)
      (by
        intro rest
        simp [e, planePointSampleOfRest, DirectionPairIndep, AffPlane.Indep])
  rw [hreindex]
  have hdrop :
      eventProb (fun data : ((Fin 3 → F) × (Fin 3 → F)) × (Fin 2 → F) =>
        ¬ DirectionPairIndep (F := F) data.1) =
        eventProb (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
          ¬ DirectionPairIndep (F := F) dirs) := by
    exact eventProb_prod_fst
      (β := Fin 2 → F)
      (fun dirs : (Fin 3 → F) × (Fin 3 → F) =>
        ¬ DirectionPairIndep (F := F) dirs)
  rw [hdrop]
  exact eventProb_directionPair_not_indep_le_inv_card (F := F)

omit [Field F] [Fintype F] [DecidableEq F] in
lemma eventProb_ge_sub_of_event_imp_or {Ω : Type*} [Fintype Ω]
    {Ideal Actual Bad : Ω → Prop}
    (hcover : ∀ ω : Ω, Ideal ω → Actual ω ∨ Bad ω) :
    eventProb Ideal - eventProb Bad ≤ eventProb Actual := by
  have hmono : eventProb Ideal ≤ eventProb (fun ω : Ω => Actual ω ∨ Bad ω) :=
    Probability.eventProb_mono hcover
  have hor :
      eventProb (fun ω : Ω => Actual ω ∨ Bad ω) ≤
        eventProb Actual + eventProb Bad := by
    have h := Probability.eventProb_union3_le
      (Ω := Ω)
      (Bad := fun ω : Ω => Actual ω ∨ Bad ω)
      (A := Actual) (B := Bad) (C := fun _ω : Ω => False)
      (by
        intro ω hω
        rcases hω with hActual | hBad
        · exact Or.inl hActual
        · exact Or.inr (Or.inl hBad))
    simpa using h
  linarith

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Finite Bonferroni lower bound: two events overlap by at least `Pr[A]+Pr[B]-1`. -/
lemma eventProb_and_ge_add_sub_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → Prop) :
    eventProb A + eventProb B - 1 ≤ eventProb (fun ω : Ω => A ω ∧ B ω) := by
  have hsub := eventProb_ge_sub_of_event_imp_or
    (Ω := Ω) (Ideal := B) (Actual := fun ω : Ω => A ω ∧ B ω)
    (Bad := fun ω : Ω => ¬ A ω)
    (fun ω hB => by
      by_cases hA : A ω
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr hA)
  have hnot := Probability.eventProb_not_eq_one_sub A
  rw [hnot] at hsub
  linarith

omit [Field F] [Fintype F] [DecidableEq F] in
lemma avg_sq_ge_sq_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ) :
    Probability.avg Z ^ (2 : ℕ) ≤ Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) := by
  classical
  unfold Probability.avg
  have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Ω)
  have hcs :
      (∑ ω : Ω, Z ω) ^ (2 : ℕ) ≤
        (Fintype.card Ω : ℝ) * ∑ ω : Ω, Z ω ^ (2 : ℕ) := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset Ω)) (f := Z)
    simpa using h
  calc
    ((∑ ω : Ω, Z ω) / (Fintype.card Ω : ℝ)) ^ (2 : ℕ)
        = (∑ ω : Ω, Z ω) ^ (2 : ℕ) /
            (Fintype.card Ω : ℝ) ^ (2 : ℕ) := by
          ring
    _ ≤ ((Fintype.card Ω : ℝ) * ∑ ω : Ω, Z ω ^ (2 : ℕ)) /
        (Fintype.card Ω : ℝ) ^ (2 : ℕ) := by
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = (∑ ω : Ω, Z ω ^ (2 : ℕ)) / (Fintype.card Ω : ℝ) := by
          field_simp [ne_of_gt hcard_pos]

omit [Field F] [Fintype F] [DecidableEq F] in
lemma sq_le_avg_sq_of_le_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) {gamma : ℝ} (hgamma_nonneg : 0 ≤ gamma)
    (hgamma : gamma ≤ Probability.avg Z) :
    gamma ^ (2 : ℕ) ≤ Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) := by
  have havg_nonneg : 0 ≤ Probability.avg Z := hgamma_nonneg.trans hgamma
  have habs : |gamma| ≤ |Probability.avg Z| := by
    simp [abs_of_nonneg hgamma_nonneg, abs_of_nonneg havg_nonneg, hgamma]
  exact (sq_le_sq.2 habs).trans (avg_sq_ge_sq_avg Z)

omit [DecidableEq F] in
/--
The point queried by the plane-point sampler is exactly uniform over `F^d`.
The base point of the sampled affine plane absorbs the direction/coordinate
shift, leaving the queried point as a uniform first coordinate.
-/
theorem planePointSample_pointAt_eventProb_eq {d : ℕ} (Q : (Fin d → F) → Prop) :
    eventProb (fun sample : AffPlane F d × (Fin 2 → F) => Q (sample.1.pointAt sample.2)) =
      eventProb Q := by
  classical
  have hreindex := Probability.eventProb_equiv (planePointSampleEquiv (F := F) (d := d))
    (fun sample : AffPlane F d × (Fin 2 → F) => Q (sample.1.pointAt sample.2))
    (fun xr : (Fin d → F) × PlanePointRest F d => Q xr.1)
    (by intro sample; rfl)
  rw [hreindex]
  exact eventProb_prod_fst (β := PlanePointRest F d) Q

/-- One-plane acceptance after reindexing a plane-point sample by point plus rest. -/
def planePointRestAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (sample : (Fin d → F) × PlanePointRest F d) : Prop :=
  planePointAccepts Tpoint Tplane (planePointSampleOfRest sample.1 sample.2)

/--
Two independent plane-point views over the same queried point both accept.  This
is the ideal resampling event used in the omitted proof that plane-point
acceptance forces plane-vs-plane consistency.
-/
def samePointPlanePointDoubleAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) : Prop :=
  planePointAccepts Tpoint Tplane (planePointSampleOfRest sample.1 sample.2.1) ∧
    planePointAccepts Tpoint Tplane (planePointSampleOfRest sample.1 sample.2.2)

/-- The two planes obtained from a same-point double plane-point sample. -/
def samePointPlanePair {d : ℕ}
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    AffPlane F d × AffPlane F d :=
  ((planePointSampleOfRest sample.1 sample.2.1).1,
    (planePointSampleOfRest sample.1 sample.2.2).1)

/-- The two sampled plane entries agree at the shared queried point. -/
def samePointPlanePairAgreesAtQuery {d : ℕ}
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    Prop :=
  MvPolynomial.eval (planePointSampleOfRest sample.1 sample.2.1).2
      (Tplane (samePointPlanePair sample).1) =
    MvPolynomial.eval (planePointSampleOfRest sample.1 sample.2.2).2
      (Tplane (samePointPlanePair sample).2)

/-- The two planes in a same-point double sample are eligible for the new test. -/
def samePointPlanePairLineIntersects {d : ℕ}
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    Prop :=
  (samePointPlanePair (F := F) sample).1.intersectByLine
    (samePointPlanePair sample).2

/--
The same-point double sample has line-intersecting planes, and their table
entries agree at the sampled query point.
-/
def samePointPlanePairQueryAgreementOnLine {d : ℕ}
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    Prop :=
  samePointPlanePairAgreesAtQuery Tplane sample ∧
    samePointPlanePairLineIntersects sample

/--
The algebraic collision event in the omitted Theorem 7 reduction: the sampled
planes are genuine, intersect in a line, and the queried point lies in the
finite agreement set of the two line restrictions.
-/
def samePointPlanePairLineAgreementCollision {d : ℕ}
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    Prop :=
  ∃ ℓ : AffLine F d,
    (samePointPlanePair (F := F) sample).1.lineIntersection
      (samePointPlanePair sample).2 ℓ ∧
    (samePointPlanePair (F := F) sample).1.Indep ∧
    (samePointPlanePair (F := F) sample).2.Indep ∧
    ∃ ℓp ℓq : AffLine F 2,
      IntersectionLineCharts (samePointPlanePair (F := F) sample).1
        (samePointPlanePair sample).2 ℓp ℓq ∧
        ∃ t : F,
          t ∈ twoLineAgreeSet
            (Tplane (samePointPlanePair (F := F) sample).1)
            (Tplane (samePointPlanePair sample).2) ℓp ℓq ∧
          (samePointPlanePair (F := F) sample).1.pointAt (ℓp.pointAt t) = sample.1 ∧
          (samePointPlanePair (F := F) sample).2.pointAt (ℓq.pointAt t) = sample.1

/--
The low-degree part of a rejecting same-point collision: the queried point lies
on the pair's intersection line, and the two line restrictions have agreement
set of size at most `r`.
-/
def samePointPlanePairSmallLineAgreementHit {d : ℕ}
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    Prop :=
  ∃ ℓ : AffLine F d,
    (samePointPlanePair (F := F) sample).1.lineIntersection
      (samePointPlanePair sample).2 ℓ ∧
    (samePointPlanePair (F := F) sample).1.Indep ∧
    (samePointPlanePair (F := F) sample).2.Indep ∧
    ∃ ℓp ℓq : AffLine F 2,
      IntersectionLineCharts (samePointPlanePair (F := F) sample).1
        (samePointPlanePair sample).2 ℓp ℓq ∧
      (twoLineAgreeSet
        (Tplane (samePointPlanePair (F := F) sample).1)
        (Tplane (samePointPlanePair sample).2) ℓp ℓq).card ≤ r ∧
      ∃ t : F,
        t ∈ twoLineAgreeSet
          (Tplane (samePointPlanePair (F := F) sample).1)
          (Tplane (samePointPlanePair sample).2) ℓp ℓq ∧
        (samePointPlanePair (F := F) sample).1.pointAt (ℓp.pointAt t) = sample.1 ∧
        (samePointPlanePair (F := F) sample).2.pointAt (ℓq.pointAt t) = sample.1

/-- Geometry defects separated out in the same-point proof of Theorem 7. -/
def samePointPlanePairReductionDefect {d : ℕ}
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    Prop :=
  ¬ (samePointPlanePair (F := F) sample).1.Indep ∨
    ¬ (samePointPlanePair (F := F) sample).2.Indep ∨
      ¬ (samePointPlanePair (F := F) sample).1.intersectByLine
        (samePointPlanePair sample).2

omit [Fintype F] [DecidableEq F] in
theorem samePointPlanePair_left_mem_query {d : ℕ}
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    (samePointPlanePair (F := F) sample).1.mem sample.1 :=
  ⟨(planePointSampleOfRest sample.1 sample.2.1).2, by simp [samePointPlanePair]⟩

omit [Fintype F] [DecidableEq F] in
theorem samePointPlanePair_right_mem_query {d : ℕ}
    (sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)) :
    (samePointPlanePair (F := F) sample).2.mem sample.1 :=
  ⟨(planePointSampleOfRest sample.1 sample.2.2).2, by simp [samePointPlanePair]⟩

omit [Fintype F] [DecidableEq F] in
/-- The first direction vector of an independent affine-plane chart is nonzero. -/
theorem AffPlane.dir1_ne_zero_of_indep {d : ℕ} {p : AffPlane F d} (hp : p.Indep) :
    p.dir1 ≠ 0 := by
  intro hzero
  have hcomb : ∀ i, (1 : F) * p.dir1 i + 0 * p.dir2 i = 0 := by
    intro i
    have hi := congrFun hzero i
    simp [hi]
  have h := hp 1 0 hcomb
  exact one_ne_zero h.1

omit [Fintype F] [DecidableEq F] in
/--
Double plane-point acceptance over the same queried point forces the two
sampled plane polynomials to agree at that point.
-/
theorem samePointPlanePairAgreesAtQuery_of_doubleAccepts {d : ℕ}
    {Tpoint : (Fin d → F) → F} {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    (haccept : samePointPlanePointDoubleAccepts Tpoint Tplane sample) :
    samePointPlanePairAgreesAtQuery Tplane sample := by
  rcases sample with ⟨x, rest₁, rest₂⟩
  have hleft : MvPolynomial.eval (planePointSampleOfRest x rest₁).2
        (Tplane (planePointSampleOfRest x rest₁).1) = Tpoint x := by
    simpa [samePointPlanePointDoubleAccepts, planePointAccepts] using haccept.1
  have hright : MvPolynomial.eval (planePointSampleOfRest x rest₂).2
        (Tplane (planePointSampleOfRest x rest₂).1) = Tpoint x := by
    simpa [samePointPlanePointDoubleAccepts, planePointAccepts] using haccept.2
  exact hleft.trans hright.symm

omit [Fintype F] [DecidableEq F] in
/--
The query of a same-point double sample lies on the intersection line whenever
the two sampled planes intersect by that line.
-/
theorem samePointPlanePair_query_mem_lineIntersection {d : ℕ}
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    {ℓ : AffLine F d}
    (hline : (samePointPlanePair (F := F) sample).1.lineIntersection
      (samePointPlanePair sample).2 ℓ) :
    ℓ.mem sample.1 := by
  exact (hline.2 sample.1).mpr
    ⟨samePointPlanePair_left_mem_query sample,
      samePointPlanePair_right_mem_query sample⟩

omit [Fintype F] [DecidableEq F] in
/--
Same-point geometry defect refinement in `F³`: apart from non-independent
plane charts, the only way two sampled planes through the query point fail to
line-intersect is that their direction spans coincide.
-/
theorem samePointPlanePairReductionDefect_imp_nonindep_or_dirSpan_eq
    {sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3)}
    (hdefect : samePointPlanePairReductionDefect (F := F) sample) :
    ¬ (samePointPlanePair (F := F) sample).1.Indep ∨
      ¬ (samePointPlanePair (F := F) sample).2.Indep ∨
        (samePointPlanePair (F := F) sample).1.dirSpan =
          (samePointPlanePair (F := F) sample).2.dirSpan := by
  rcases hdefect with hleft | hright | hnotInter
  · exact Or.inl hleft
  · exact Or.inr (Or.inl hright)
  · by_cases hleft : (samePointPlanePair (F := F) sample).1.Indep
    · by_cases hright : (samePointPlanePair (F := F) sample).2.Indep
      · by_cases hspan :
          (samePointPlanePair (F := F) sample).1.dirSpan =
            (samePointPlanePair (F := F) sample).2.dirSpan
        · exact Or.inr (Or.inr hspan)
        · exfalso
          obtain ⟨ℓ, hline⟩ :=
            exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne
              hleft hright
              (samePointPlanePair_left_mem_query sample)
              (samePointPlanePair_right_mem_query sample)
              hspan
          exact hnotInter ⟨ℓ, hline⟩
      · exact Or.inr (Or.inl hright)
    · exact Or.inl hleft

omit [Fintype F] [DecidableEq F] in
/--
If the two planes in a same-point sample have identical direction spans, then
the first direction of the left plane lies in the right plane's direction span.
-/
theorem samePointPlanePair_dirSpan_eq_imp_leftDir1_mem_rightDirSpan
    {sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3)}
    (hspan : (samePointPlanePair (F := F) sample).1.dirSpan =
      (samePointPlanePair (F := F) sample).2.dirSpan) :
    (samePointPlanePair (F := F) sample).1.dir1 ∈
      (samePointPlanePair (F := F) sample).2.dirSpan := by
  rw [← hspan]
  exact Submodule.subset_span (by simp)

omit [DecidableEq F] in
/--
For same-point samples, after conditioning on the query and the left residual
randomness, an independent left plane contributes a fixed nonzero direction.
The right residual span contains it with probability at most `1 / |F|`.
-/
theorem eventProb_samePoint_leftIndep_and_leftDir1_mem_rightDirSpan_le_inv_card :
    eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.Indep ∧
        (samePointPlanePair (F := F) sample).1.dir1 ∈
          (samePointPlanePair (F := F) sample).2.dirSpan) ≤
        1 / (Fintype.card F : ℝ) := by
  classical
  refine Probability.eventProb_prod_rightAssoc_le_of_last_fiber_bound
    (A := Fin 3 → F) (B := PlanePointRest F 3) (C := PlanePointRest F 3)
    (E := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.Indep ∧
        (samePointPlanePair (F := F) sample).1.dir1 ∈
          (samePointPlanePair (F := F) sample).2.dirSpan)
    ?_
  intro x rest₁
  by_cases hleft : (planePointSampleOfRest x rest₁).1.Indep
  · refine (Probability.eventProb_mono ?_).trans
      (eventProb_planePointRest_dir_mem_dirSpan_le_inv_card (F := F) x
        (v := (planePointSampleOfRest x rest₁).1.dir1)
        (AffPlane.dir1_ne_zero_of_indep hleft))
    intro rest₂ hrest₂
    simpa [samePointPlanePair] using hrest₂.2
  · have hnonneg : 0 ≤ 1 / (Fintype.card F : ℝ) :=
      div_nonneg zero_le_one (Nat.cast_nonneg _)
    calc
      eventProb (fun rest₂ : PlanePointRest F 3 =>
          (samePointPlanePair (F := F) (x, (rest₁, rest₂))).1.Indep ∧
            (samePointPlanePair (F := F) (x, (rest₁, rest₂))).1.dir1 ∈
              (samePointPlanePair (F := F) (x, (rest₁, rest₂))).2.dirSpan)
          ≤ eventProb (fun _rest₂ : PlanePointRest F 3 => False) := by
            refine Probability.eventProb_mono ?_
            intro rest₂ hrest₂
            exact hleft (by simpa [samePointPlanePair] using hrest₂.1)
      _ = 0 := by simp
      _ ≤ 1 / (Fintype.card F : ℝ) := hnonneg

omit [DecidableEq F] in
/--
Equality of the two direction spans in a same-point sample is covered by the
left non-independence event plus a fixed-direction incidence event of mass
`≤ 1 / |F|`.
-/
theorem eventProb_samePointPlanePair_dirSpan_eq_le_leftNonindep_add_inv_card :
    eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.dirSpan =
        (samePointPlanePair (F := F) sample).2.dirSpan) ≤
      eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        ¬ (samePointPlanePair (F := F) sample).1.Indep) +
        1 / (Fintype.card F : ℝ) := by
  have hcover := Probability.eventProb_union3_le
    (Bad := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.dirSpan =
        (samePointPlanePair (F := F) sample).2.dirSpan)
    (A := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).1.Indep)
    (B := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.Indep ∧
        (samePointPlanePair (F := F) sample).1.dir1 ∈
          (samePointPlanePair (F := F) sample).2.dirSpan)
    (C := fun _sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      False)
    (by
      intro sample hspan
      by_cases hleft : (samePointPlanePair (F := F) sample).1.Indep
      · exact Or.inr (Or.inl
          ⟨hleft, samePointPlanePair_dirSpan_eq_imp_leftDir1_mem_rightDirSpan hspan⟩)
      · exact Or.inl hleft)
  have hdir :=
    eventProb_samePoint_leftIndep_and_leftDir1_mem_rightDirSpan_le_inv_card (F := F)
  have hfalse :
      eventProb (fun _sample :
        (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) => False) = 0 := by
    simp
  calc
    eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.dirSpan =
        (samePointPlanePair (F := F) sample).2.dirSpan)
        ≤
          eventProb
            (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
              ¬ (samePointPlanePair (F := F) sample).1.Indep) +
            eventProb
              (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
                (samePointPlanePair (F := F) sample).1.Indep ∧
                  (samePointPlanePair (F := F) sample).1.dir1 ∈
                    (samePointPlanePair (F := F) sample).2.dirSpan) +
              eventProb
                (fun _sample :
                  (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) => False) :=
          hcover
    _ ≤ eventProb
          (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
            ¬ (samePointPlanePair (F := F) sample).1.Indep) +
          1 / (Fintype.card F : ℝ) := by
        nlinarith

omit [DecidableEq F] in
/--
Probability form of the same-point geometry defect refinement: in dimension
three, defects are covered by the two non-independence events and equality of
the sampled direction spans.
-/
theorem eventProb_samePointPlanePairReductionDefect_le_nonindep_add_dirSpan_eq :
    eventProb (samePointPlanePairReductionDefect
      (F := F) (d := 3)) ≤
      eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        ¬ (samePointPlanePair (F := F) sample).1.Indep) +
        eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
          ¬ (samePointPlanePair (F := F) sample).2.Indep) +
          eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
            (samePointPlanePair (F := F) sample).1.dirSpan =
              (samePointPlanePair (F := F) sample).2.dirSpan) := by
  exact Probability.eventProb_union3_le
    (Bad := samePointPlanePairReductionDefect (F := F) (d := 3))
    (A := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).1.Indep)
    (B := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).2.Indep)
    (C := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.dirSpan =
        (samePointPlanePair (F := F) sample).2.dirSpan)
    (fun sample hsample =>
      samePointPlanePairReductionDefect_imp_nonindep_or_dirSpan_eq hsample)

omit [DecidableEq F] in
/--
Sharper symbolic same-point defect bound: a defect is covered by the two
non-independent plane events and one fixed-direction span event.  This avoids
paying for the direction-span equality as a separate event.
-/
theorem eventProb_samePointPlanePairReductionDefect_le_two_nonindep_add_inv_card :
    eventProb (samePointPlanePairReductionDefect (F := F) (d := 3)) ≤
      eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        ¬ (samePointPlanePair (F := F) sample).1.Indep) +
        eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
          ¬ (samePointPlanePair (F := F) sample).2.Indep) +
          1 / (Fintype.card F : ℝ) := by
  have hcover := Probability.eventProb_union3_le
    (Bad := samePointPlanePairReductionDefect (F := F) (d := 3))
    (A := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).1.Indep)
    (B := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).2.Indep)
    (C := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      (samePointPlanePair (F := F) sample).1.Indep ∧
        (samePointPlanePair (F := F) sample).1.dir1 ∈
          (samePointPlanePair (F := F) sample).2.dirSpan)
    (by
      intro sample hsample
      rcases samePointPlanePairReductionDefect_imp_nonindep_or_dirSpan_eq hsample with
        hleft | hright | hspan
      · exact Or.inl hleft
      · exact Or.inr (Or.inl hright)
      · by_cases hleft : (samePointPlanePair (F := F) sample).1.Indep
        · exact Or.inr (Or.inr
            ⟨hleft, samePointPlanePair_dirSpan_eq_imp_leftDir1_mem_rightDirSpan hspan⟩)
        · exact Or.inl hleft)
  have hdir :=
    eventProb_samePoint_leftIndep_and_leftDir1_mem_rightDirSpan_le_inv_card (F := F)
  nlinarith

omit [DecidableEq F] in
/--
Quantitative same-point geometry-defect bound after the fixed-direction count:
the only remaining non-bookkeeping terms are the two non-independence events.
-/
theorem eventProb_samePointPlanePairReductionDefect_le_nonindep_add_inv_card :
    eventProb (samePointPlanePairReductionDefect (F := F) (d := 3)) ≤
      2 *
          eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
            ¬ (samePointPlanePair (F := F) sample).1.Indep) +
        eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
          ¬ (samePointPlanePair (F := F) sample).2.Indep) +
          1 / (Fintype.card F : ℝ) := by
  have hdefect :=
    eventProb_samePointPlanePairReductionDefect_le_nonindep_add_dirSpan_eq (F := F)
  have hspan :=
    eventProb_samePointPlanePair_dirSpan_eq_le_leftNonindep_add_inv_card (F := F)
  nlinarith

omit [DecidableEq F] in
/--
The left plane in a same-point double sample is non-independent with probability
`≤ 1 / |F|`.
-/
theorem eventProb_samePointPlanePair_left_not_indep_le_inv_card :
    eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).1.Indep) ≤
        1 / (Fintype.card F : ℝ) := by
  refine Probability.eventProb_prod_rightAssoc_le_of_middle_fiber_bound
    (A := Fin 3 → F) (B := PlanePointRest F 3) (C := PlanePointRest F 3)
    (E := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).1.Indep)
    ?_
  intro x rest₂
  refine (Probability.eventProb_mono ?_).trans
    (eventProb_planePointRest_not_indep_le_inv_card (F := F) x)
  intro rest₁ hrest₁
  simpa [samePointPlanePair] using hrest₁

omit [DecidableEq F] in
/--
The right plane in a same-point double sample is non-independent with probability
`≤ 1 / |F|`.
-/
theorem eventProb_samePointPlanePair_right_not_indep_le_inv_card :
    eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).2.Indep) ≤
        1 / (Fintype.card F : ℝ) := by
  refine Probability.eventProb_prod_rightAssoc_le_of_last_fiber_bound
    (A := Fin 3 → F) (B := PlanePointRest F 3) (C := PlanePointRest F 3)
    (E := fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
      ¬ (samePointPlanePair (F := F) sample).2.Indep)
    ?_
  intro x rest₁
  refine (Probability.eventProb_mono ?_).trans
    (eventProb_planePointRest_not_indep_le_inv_card (F := F) x)
  intro rest₂ hrest₂
  simpa [samePointPlanePair] using hrest₂

omit [DecidableEq F] in
/-- Concrete same-point geometry-defect estimate used in the Theorem 7 reduction. -/
theorem eventProb_samePointPlanePairReductionDefect_le_four_inv_card :
    eventProb (samePointPlanePairReductionDefect (F := F) (d := 3)) ≤
      4 / (Fintype.card F : ℝ) := by
  have hgeom :=
    eventProb_samePointPlanePairReductionDefect_le_nonindep_add_inv_card (F := F)
  have hleft := eventProb_samePointPlanePair_left_not_indep_le_inv_card (F := F)
  have hright := eventProb_samePointPlanePair_right_not_indep_le_inv_card (F := F)
  have htarget :
      eventProb (samePointPlanePairReductionDefect (F := F) (d := 3)) ≤
        4 * (1 / (Fintype.card F : ℝ)) := by
    nlinarith
  simpa [div_eq_mul_inv] using htarget

omit [DecidableEq F] in
/--
Sharper concrete same-point geometry-defect estimate for the Theorem 7
reduction: two non-independent-plane losses and one direction-span loss.
-/
theorem eventProb_samePointPlanePairReductionDefect_le_three_inv_card :
    eventProb (samePointPlanePairReductionDefect (F := F) (d := 3)) ≤
      3 / (Fintype.card F : ℝ) := by
  have hgeom :=
    eventProb_samePointPlanePairReductionDefect_le_two_nonindep_add_inv_card (F := F)
  have hleft := eventProb_samePointPlanePair_left_not_indep_le_inv_card (F := F)
  have hright := eventProb_samePointPlanePair_right_not_indep_le_inv_card (F := F)
  have htarget :
      eventProb (samePointPlanePairReductionDefect (F := F) (d := 3)) ≤
        3 * (1 / (Fintype.card F : ℝ)) := by
    nlinarith
  simpa [div_eq_mul_inv] using htarget

omit [Fintype F] [DecidableEq F] in
/--
Pointwise form of the omitted Theorem 7 reduction: a double-accepted same-point
sample supplies an explicit agreement point on the two sampled plane entries.
-/
theorem exists_planeCoordinate_agreement_of_samePointDoubleAccepts {d : ℕ}
    {Tpoint : (Fin d → F) → F} {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    (haccept : samePointPlanePointDoubleAccepts Tpoint Tplane sample) :
    ∃ st su : Fin 2 → F,
      (samePointPlanePair (F := F) sample).1.pointAt st = sample.1 ∧
      (samePointPlanePair sample).2.pointAt su = sample.1 ∧
      MvPolynomial.eval st (Tplane (samePointPlanePair sample).1) =
        MvPolynomial.eval su (Tplane (samePointPlanePair sample).2) := by
  refine ⟨(planePointSampleOfRest sample.1 sample.2.1).2,
    (planePointSampleOfRest sample.1 sample.2.2).2, ?_, ?_, ?_⟩
  · simp [samePointPlanePair]
  · simp [samePointPlanePair]
  · exact samePointPlanePairAgreesAtQuery_of_doubleAccepts haccept

/--
Pointwise low-degree-test reduction step: if a same-point double sample accepts
and the two sampled genuine planes intersect in a line, then either the
plane-vs-plane test accepts that pair, or the queried point is an explicit
agreement parameter on the pair's intersection line.
-/
theorem samePointDoubleAccepts_imp_planePairAccepts_or_exists_twoLineAgreeSet
    {d : ℕ}
    {Tpoint : (Fin d → F) → F} {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    {ℓ : AffLine F d}
    (hleft : (samePointPlanePair (F := F) sample).1.Indep)
    (hright : (samePointPlanePair (F := F) sample).2.Indep)
    (hline : (samePointPlanePair (F := F) sample).1.lineIntersection
      (samePointPlanePair sample).2 ℓ)
    (haccept : samePointPlanePointDoubleAccepts Tpoint Tplane sample) :
    planePairAccepts Tplane (samePointPlanePair (F := F) sample) ∨
      ∃ ℓp ℓq : AffLine F 2,
        IntersectionLineCharts (samePointPlanePair (F := F) sample).1
          (samePointPlanePair sample).2 ℓp ℓq ∧
          ∃ t : F,
            t ∈ twoLineAgreeSet
              (Tplane (samePointPlanePair (F := F) sample).1)
              (Tplane (samePointPlanePair sample).2) ℓp ℓq ∧
            (samePointPlanePair (F := F) sample).1.pointAt (ℓp.pointAt t) = sample.1 ∧
            (samePointPlanePair (F := F) sample).2.pointAt (ℓq.pointAt t) = sample.1 := by
  by_cases hpq : planePairAccepts Tplane (samePointPlanePair (F := F) sample)
  · exact Or.inl hpq
  · obtain ⟨ℓp, ℓq, hcharts⟩ :=
      exists_intersectionLineCharts_of_lineIntersection_of_indep hleft hright hline
    obtain ⟨st, su, hst, hsu, hagree⟩ :=
      exists_planeCoordinate_agreement_of_samePointDoubleAccepts haccept
    obtain ⟨t, htp, htq⟩ := hcharts.covers sample.1 st su hst hsu
    have hmem :
        t ∈ twoLineAgreeSet
          (Tplane (samePointPlanePair (F := F) sample).1)
          (Tplane (samePointPlanePair sample).2) ℓp ℓq := by
      simp [twoLineAgreeSet, htp, htq, hagree]
    exact Or.inr ⟨ℓp, ℓq, hcharts, t, hmem, by rw [htp, hst], by rw [htq, hsu]⟩

/--
Algebraic part of the same-point reduction: if the sampled pair rejects but the
same-point query lands on its intersection line, that query is a small line-hit:
it lies in an agreement set of size at most `r`.
-/
theorem samePointPlanePairLineAgreementCollision_imp_smallLineAgreementHit_of_reject
    {d r : ℕ}
    {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    (hcollision : samePointPlanePairLineAgreementCollision Tplane sample)
    (hreject : ¬ planePairAccepts Tplane (samePointPlanePair (F := F) sample)) :
    samePointPlanePairSmallLineAgreementHit Tplane r sample := by
  rcases hcollision with ⟨ℓ, hline, hleft, hright, ℓp, ℓq, hcharts, t, ht, hp, hq⟩
  refine ⟨ℓ, hline, hleft, hright, ℓp, ℓq, hcharts, ?_, t, ht, hp, hq⟩
  exact hTdeg.twoLineAgreeSet_card_le_of_not_planePairAccepts hline hcharts hreject

/--
A small line-hit event is in particular a line-eligible same-point query
agreement event.  The independence fields make the plane coordinates at the
sampled query unique, so the agreement point in the intersection chart is the
same coordinate queried by the plane-point samples.
-/
theorem samePointPlanePairSmallLineAgreementHit_imp_queryAgreementOnLine
    {d r : ℕ}
    {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    (hsmall : samePointPlanePairSmallLineAgreementHit Tplane r sample) :
    samePointPlanePairQueryAgreementOnLine Tplane sample := by
  rcases hsmall with
    ⟨ℓ, hline, hleft, hright, ℓp, ℓq, _hcharts, _hcard, t, ht, hp, hq⟩
  constructor
  · have hleftQuery :
        (samePointPlanePair (F := F) sample).1.pointAt
            (planePointSampleOfRest sample.1 sample.2.1).2 = sample.1 := by
      simp [samePointPlanePair]
    have hrightQuery :
        (samePointPlanePair (F := F) sample).2.pointAt
            (planePointSampleOfRest sample.1 sample.2.2).2 = sample.1 := by
      simp [samePointPlanePair]
    have hleftCoord :
        ℓp.pointAt t = (planePointSampleOfRest sample.1 sample.2.1).2 :=
      (samePointPlanePair (F := F) sample).1.pointAt_injective_of_indep hleft
        (hp.trans hleftQuery.symm)
    have hrightCoord :
        ℓq.pointAt t = (planePointSampleOfRest sample.1 sample.2.2).2 :=
      (samePointPlanePair (F := F) sample).2.pointAt_injective_of_indep hright
        (hq.trans hrightQuery.symm)
    unfold samePointPlanePairAgreesAtQuery
    rw [← hleftCoord, ← hrightCoord]
    simpa [twoLineAgreeSet] using ht
  · exact ⟨ℓ, hline⟩

/--
Event cover for the omitted Theorem 7 reduction.  A double-accepted same-point
sample either already gives an accepting plane pair, lands in a low-degree
line-agreement collision, or falls into an explicit geometry defect event.
-/
theorem samePointDoubleAccepts_imp_planePairAccepts_or_collision_or_defect
    {d : ℕ}
    {Tpoint : (Fin d → F) → F} {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    (haccept : samePointPlanePointDoubleAccepts Tpoint Tplane sample) :
    planePairAccepts Tplane (samePointPlanePair (F := F) sample) ∨
      samePointPlanePairLineAgreementCollision Tplane sample ∨
        samePointPlanePairReductionDefect (F := F) sample := by
  by_cases hleft : (samePointPlanePair (F := F) sample).1.Indep
  · by_cases hright : (samePointPlanePair (F := F) sample).2.Indep
    · by_cases hinter :
        (samePointPlanePair (F := F) sample).1.intersectByLine
          (samePointPlanePair sample).2
      · obtain ⟨ℓ, hline⟩ := hinter
        rcases samePointDoubleAccepts_imp_planePairAccepts_or_exists_twoLineAgreeSet
            hleft hright hline haccept with hpair | hcollision
        · exact Or.inl hpair
        · rcases hcollision with ⟨ℓp, ℓq, hcharts, t, ht, hp, hq⟩
          exact Or.inr (Or.inl
            ⟨ℓ, hline, hleft, hright, ℓp, ℓq, hcharts, t, ht, hp, hq⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hinter)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hright)))
  · exact Or.inr (Or.inr (Or.inl hleft))

/--
Probability form of the same-point Theorem 7 reduction cover: double acceptance
is bounded by same-point plane-pair acceptance plus the line-collision and
geometry-defect events.
-/
theorem samePointDoubleAcceptProb_le_planePairAccept_add_collision_add_defect {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) :
    eventProb (samePointPlanePointDoubleAccepts Tpoint Tplane) ≤
      eventProb (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) +
        eventProb (samePointPlanePairLineAgreementCollision Tplane) +
          eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) := by
  exact Probability.eventProb_union3_le
    (Bad := samePointPlanePointDoubleAccepts Tpoint Tplane)
    (A := fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
      planePairAccepts Tplane (samePointPlanePair sample))
    (B := samePointPlanePairLineAgreementCollision Tplane)
    (C := samePointPlanePairReductionDefect (F := F) (d := d))
    (fun sample hsample =>
      samePointDoubleAccepts_imp_planePairAccepts_or_collision_or_defect hsample)

/--
Sharper event cover for the omitted Theorem 7 reduction.  If the same-point
sample does not already give an accepting plane pair, the low-degree hypothesis
turns its line-agreement collision into a hit on an agreement set of size
`≤ r`.
-/
theorem samePointDoubleAccepts_imp_planePairAccepts_or_smallLineHit_or_defect
    {d r : ℕ}
    {Tpoint : (Fin d → F) → F} {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    (haccept : samePointPlanePointDoubleAccepts Tpoint Tplane sample) :
    planePairAccepts Tplane (samePointPlanePair (F := F) sample) ∨
      samePointPlanePairSmallLineAgreementHit Tplane r sample ∨
        samePointPlanePairReductionDefect (F := F) sample := by
  by_cases hpq : planePairAccepts Tplane (samePointPlanePair (F := F) sample)
  · exact Or.inl hpq
  · by_cases hleft : (samePointPlanePair (F := F) sample).1.Indep
    · by_cases hright : (samePointPlanePair (F := F) sample).2.Indep
      · by_cases hinter :
          (samePointPlanePair (F := F) sample).1.intersectByLine
            (samePointPlanePair sample).2
        · obtain ⟨ℓ, hline⟩ := hinter
          rcases samePointDoubleAccepts_imp_planePairAccepts_or_exists_twoLineAgreeSet
              hleft hright hline haccept with hpair | hcollision
          · exact False.elim (hpq hpair)
          · rcases hcollision with ⟨ℓp, ℓq, hcharts, t, ht, hp, hq⟩
            have hcoll : samePointPlanePairLineAgreementCollision Tplane sample :=
              ⟨ℓ, hline, hleft, hright, ℓp, ℓq, hcharts, t, ht, hp, hq⟩
            exact Or.inr (Or.inl
              (samePointPlanePairLineAgreementCollision_imp_smallLineAgreementHit_of_reject
                hTdeg hcoll hpq))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hinter)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hright)))
    · exact Or.inr (Or.inr (Or.inl hleft))

/--
Probability form of the sharpened same-point cover: double acceptance is bounded
by same-point plane-pair acceptance plus the small line-hit event and the
explicit geometry defect.
-/
theorem samePointDoubleAcceptProb_le_planePairAccept_add_smallLineHit_add_defect
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (hTdeg : PlaneTableDegreeLE Tplane r) :
    eventProb (samePointPlanePointDoubleAccepts Tpoint Tplane) ≤
      eventProb (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) +
        eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) +
          eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) := by
  exact Probability.eventProb_union3_le
    (Bad := samePointPlanePointDoubleAccepts Tpoint Tplane)
    (A := fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
      planePairAccepts Tplane (samePointPlanePair sample))
    (B := samePointPlanePairSmallLineAgreementHit Tplane r)
    (C := samePointPlanePairReductionDefect (F := F) (d := d))
    (fun sample hsample =>
      samePointDoubleAccepts_imp_planePairAccepts_or_smallLineHit_or_defect
        hTdeg hsample)

omit [Fintype F] [DecidableEq F] in
theorem samePointDoubleAccepts_imp_queryAgreementOnLine_or_badGeometry {d : ℕ}
    {Tpoint : (Fin d → F) → F} {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d)}
    (haccept : samePointPlanePointDoubleAccepts Tpoint Tplane sample) :
    samePointPlanePairQueryAgreementOnLine Tplane sample ∨
      ¬ samePointPlanePairLineIntersects (F := F) sample := by
  by_cases hline : samePointPlanePairLineIntersects (F := F) sample
  · exact Or.inl
      ⟨samePointPlanePairAgreesAtQuery_of_doubleAccepts haccept, hline⟩
  · exact Or.inr hline

omit [DecidableEq F] in
theorem planePointAcceptProb_eq_avg_restAcceptProb {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) :
    planePointAcceptProb Tpoint Tplane =
      Probability.avg (fun x : Fin d → F =>
        eventProb (fun rest : PlanePointRest F d =>
          planePointAccepts Tpoint Tplane (planePointSampleOfRest x rest))) := by
  unfold planePointAcceptProb
  have hreindex := Probability.eventProb_equiv (planePointSampleEquiv (F := F) (d := d))
    (planePointAccepts Tpoint Tplane)
    (planePointRestAccepts Tpoint Tplane)
    (by
      intro sample
      change planePointAccepts Tpoint Tplane sample ↔
        planePointAccepts Tpoint Tplane
          ((planePointSampleEquiv (F := F) (d := d)).symm
            ((planePointSampleEquiv (F := F) (d := d)) sample))
      have hsample :
          (planePointSampleEquiv (F := F) (d := d)).symm
              ((planePointSampleEquiv (F := F) (d := d)) sample) = sample :=
        (planePointSampleEquiv (F := F) (d := d)).left_inv sample
      rw [hsample])
  rw [hreindex]
  rw [Probability.eventProb_prod_eq_avg_right]
  rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem eventProb_two_independent_success_eq_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) :
    eventProb (fun pair : Ω × Ω => P pair.1 ∧ P pair.2) =
      eventProb P ^ (2 : ℕ) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  have hfiber : ∀ x : Ω,
      eventProb (fun y : Ω => P x ∧ P y) = (if P x then eventProb P else 0) := by
    intro x
    unfold eventProb Probability.avg
    by_cases hx : P x
    · simp [hx]
    · simp [hx]
  simp_rw [hfiber]
  unfold Probability.avg
  have hsum :
      (∑ x : Ω, if P x then eventProb P else 0) =
        (∑ x : Ω, if P x then (1 : ℝ) else 0) * eventProb P := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _hx
    by_cases hp : P x <;> simp [hp]
  rw [hsum]
  unfold eventProb Probability.avg
  ring_nf

omit [DecidableEq F] in
theorem samePointPlanePointDoubleAcceptProb_eq_avg_sq {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) :
    eventProb (samePointPlanePointDoubleAccepts Tpoint Tplane) =
      Probability.avg (fun x : Fin d → F =>
        eventProb (fun rest : PlanePointRest F d =>
          planePointAccepts Tpoint Tplane (planePointSampleOfRest x rest)) ^ (2 : ℕ)) := by
  rw [Probability.eventProb_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext x
  exact eventProb_two_independent_success_eq_sq
    (fun rest : PlanePointRest F d =>
      planePointAccepts Tpoint Tplane (planePointSampleOfRest x rest))

omit [DecidableEq F] in
/--
Finite resampling step for Theorem 7: if the plane-point test accepts with
probability at least `gamma`, then two independent plane-point views sharing the
same queried point both accept with probability at least `gamma^2`.
-/
theorem sq_le_samePointPlanePointDoubleAcceptProb_of_le_planePointAccept {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤ eventProb (samePointPlanePointDoubleAccepts Tpoint Tplane) := by
  rw [samePointPlanePointDoubleAcceptProb_eq_avg_sq]
  rw [planePointAcceptProb_eq_avg_restAcceptProb] at haccept
  exact sq_le_avg_sq_of_le_avg
    (fun x : Fin d → F =>
      eventProb (fun rest : PlanePointRest F d =>
        planePointAccepts Tpoint Tplane (planePointSampleOfRest x rest)))
    hgamma_nonneg haccept

/--
If plane-point acceptance is at least `gamma`, then `gamma²` is covered by the
same-point plane-pair acceptance event, the line-agreement collision event, and
the explicit geometry-defect event.
-/
theorem sq_le_samePointPlanePairAccept_add_collision_add_defect_of_le_planePointAccept
    {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      eventProb (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) +
        eventProb (samePointPlanePairLineAgreementCollision Tplane) +
          eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) := by
  have hsq :=
    sq_le_samePointPlanePointDoubleAcceptProb_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  have hcover :=
    samePointDoubleAcceptProb_le_planePairAccept_add_collision_add_defect Tpoint Tplane
  exact hsq.trans hcover

/--
Sharper low-degree form of the same estimate: after separating already
accepting plane pairs, every rejecting same-point agreement is a hit on a line
agreement set of size at most `r`.
-/
theorem sq_le_samePointPlanePairAccept_add_smallLineHit_add_defect_of_le_planePointAccept
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      eventProb (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) +
        eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) +
          eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) := by
  have hsq :=
    sq_le_samePointPlanePointDoubleAcceptProb_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  have hcover :=
    samePointDoubleAcceptProb_le_planePairAccept_add_smallLineHit_add_defect
      Tpoint Tplane hTdeg
  exact hsq.trans hcover

/--
Subtracted form of the same estimate: after paying for the collision and defect
events, same-point plane-pair acceptance has mass at least `gamma²`.
-/
theorem sq_sub_collision_sub_defect_le_samePointPlanePairAccept_of_le_planePointAccept
    {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) -
          eventProb (samePointPlanePairLineAgreementCollision Tplane) -
            eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) ≤
      eventProb (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) := by
  have h :=
    sq_le_samePointPlanePairAccept_add_collision_add_defect_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  nlinarith

/--
Dimension-three form after the finite-geometry estimate: the symbolic geometry
defect cost is at most `4 / |F|`.
-/
theorem sq_sub_collision_sub_four_inv_card_le_samePointPlanePairAccept_of_le_planePointAccept
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) -
          eventProb (samePointPlanePairLineAgreementCollision Tplane) -
            4 / (Fintype.card F : ℝ) ≤
      eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        planePairAccepts Tplane (samePointPlanePair sample)) := by
  have hsymbolic :=
    sq_sub_collision_sub_defect_le_samePointPlanePairAccept_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  have hdefect := eventProb_samePointPlanePairReductionDefect_le_four_inv_card (F := F)
  nlinarith

/--
Subtracted low-degree form: after paying for small line hits and explicit
geometry defects, same-point plane-pair acceptance has mass at least `gamma²`.
-/
theorem sq_sub_smallLineHit_sub_defect_le_samePointPlanePairAccept_of_le_planePointAccept
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) -
          eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) -
            eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) ≤
      eventProb (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) := by
  have h :=
    sq_le_samePointPlanePairAccept_add_smallLineHit_add_defect_of_le_planePointAccept
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  nlinarith

/--
Dimension-three low-degree form after the same-point geometry estimate: the
explicit defect cost is at most `4 / |F|`.
-/
theorem sq_sub_smallLineHit_sub_four_inv_card_le_samePointPlanePairAccept_of_le_planePointAccept
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) {r : ℕ} {gamma : ℝ}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) -
          eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) -
            4 / (Fintype.card F : ℝ) ≤
      eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        planePairAccepts Tplane (samePointPlanePair sample)) := by
  have hsymbolic :=
    sq_sub_smallLineHit_sub_defect_le_samePointPlanePairAccept_of_le_planePointAccept
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  have hdefect := eventProb_samePointPlanePairReductionDefect_le_four_inv_card (F := F)
  nlinarith

/--
Dimension-three low-degree form with the sharper same-point geometry estimate:
the explicit defect cost is at most `3 / |F|`.
-/
theorem sq_sub_smallLineHit_sub_three_inv_card_le_samePointPlanePairAccept_of_le_planePointAccept
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) {r : ℕ} {gamma : ℝ}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) -
          eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) -
            3 / (Fintype.card F : ℝ) ≤
      eventProb (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        planePairAccepts Tplane (samePointPlanePair sample)) := by
  have hsymbolic :=
    sq_sub_smallLineHit_sub_defect_le_samePointPlanePairAccept_of_le_planePointAccept
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  have hdefect := eventProb_samePointPlanePairReductionDefect_le_three_inv_card (F := F)
  nlinarith

/--
Contrapositive bookkeeping for Theorem 7: if same-point plane-pair acceptance is
small while plane-point acceptance is at least `gamma`, then the line-collision
event must absorb the remaining `gamma²` mass after geometry defects.
-/
theorem sq_sub_samePointPlanePairAccept_sub_defect_le_collision_of_le_planePointAccept
    {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma eta : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane)
    (hpair : eventProb
      (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) ≤ eta) :
    gamma ^ (2 : ℕ) - eta -
          eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) ≤
      eventProb (samePointPlanePairLineAgreementCollision Tplane) := by
  have h :=
    sq_le_samePointPlanePairAccept_add_collision_add_defect_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  nlinarith

/--
Contrapositive bookkeeping with the geometry defect already bounded by
`4 / |F|`.
-/
theorem sq_sub_samePointPlanePairAccept_sub_four_inv_card_le_collision_of_le_planePointAccept
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) {gamma eta : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane)
    (hpair : eventProb
      (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        planePairAccepts Tplane (samePointPlanePair sample)) ≤ eta) :
    gamma ^ (2 : ℕ) - eta - 4 / (Fintype.card F : ℝ) ≤
      eventProb (samePointPlanePairLineAgreementCollision Tplane) := by
  have hsymbolic :=
    sq_sub_samePointPlanePairAccept_sub_defect_le_collision_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept hpair
  have hdefect := eventProb_samePointPlanePairReductionDefect_le_four_inv_card (F := F)
  nlinarith

/--
Contrapositive low-degree bookkeeping: if same-point plane-pair acceptance is
small while plane-point acceptance is at least `gamma`, the small line-hit event
must absorb the remaining `gamma²` mass after geometry defects.
-/
theorem sq_sub_samePointPlanePairAccept_sub_defect_le_smallLineHit_of_le_planePointAccept
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma eta : ℝ}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane)
    (hpair : eventProb
      (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
        planePairAccepts Tplane (samePointPlanePair sample)) ≤ eta) :
    gamma ^ (2 : ℕ) - eta -
          eventProb (samePointPlanePairReductionDefect (F := F) (d := d)) ≤
      eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) := by
  have h :=
    sq_le_samePointPlanePairAccept_add_smallLineHit_add_defect_of_le_planePointAccept
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  nlinarith

/--
Contrapositive low-degree bookkeeping with the geometry defect already bounded
by `4 / |F|`.
-/
theorem sq_sub_samePointPlanePairAccept_sub_four_inv_card_le_smallLineHit_of_le_planePointAccept
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) {r : ℕ} {gamma eta : ℝ}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane)
    (hpair : eventProb
      (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        planePairAccepts Tplane (samePointPlanePair sample)) ≤ eta) :
    gamma ^ (2 : ℕ) - eta - 4 / (Fintype.card F : ℝ) ≤
      eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) := by
  have hsymbolic :=
    sq_sub_samePointPlanePairAccept_sub_defect_le_smallLineHit_of_le_planePointAccept
      Tpoint Tplane hTdeg hgamma_nonneg haccept hpair
  have hdefect := eventProb_samePointPlanePairReductionDefect_le_four_inv_card (F := F)
  nlinarith

/--
Contrapositive low-degree bookkeeping with the sharper same-point geometry
estimate `3 / |F|`.
-/
theorem sq_sub_samePointPlanePairAccept_sub_three_inv_card_le_smallLineHit_of_le_planePointAccept
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) {r : ℕ} {gamma eta : ℝ}
    (hTdeg : PlaneTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane)
    (hpair : eventProb
      (fun sample : (Fin 3 → F) × (PlanePointRest F 3 × PlanePointRest F 3) =>
        planePairAccepts Tplane (samePointPlanePair sample)) ≤ eta) :
    gamma ^ (2 : ℕ) - eta - 3 / (Fintype.card F : ℝ) ≤
      eventProb (samePointPlanePairSmallLineAgreementHit Tplane r) := by
  have hsymbolic :=
    sq_sub_samePointPlanePairAccept_sub_defect_le_smallLineHit_of_le_planePointAccept
      Tpoint Tplane hTdeg hgamma_nonneg haccept hpair
  have hdefect := eventProb_samePointPlanePairReductionDefect_le_three_inv_card (F := F)
  nlinarith

omit [DecidableEq F] in
/--
Plane-point acceptance yields many line-eligible same-point pairs with agreement
at the queried point, up to the explicit bad-geometry event that the two sampled
planes fail to intersect by a line.
-/
theorem sq_sub_badGeometry_le_queryAgreementOnLineProb_of_le_planePointAccept {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) -
        eventProb (fun sample : (Fin d → F) × (PlanePointRest F d × PlanePointRest F d) =>
          ¬ samePointPlanePairLineIntersects (F := F) sample) ≤
      eventProb (samePointPlanePairQueryAgreementOnLine Tplane) := by
  have hsq :=
    sq_le_samePointPlanePointDoubleAcceptProb_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  have hsub := eventProb_ge_sub_of_event_imp_or
    (Ω := (Fin d → F) × (PlanePointRest F d × PlanePointRest F d))
    (Ideal := samePointPlanePointDoubleAccepts Tpoint Tplane)
    (Actual := samePointPlanePairQueryAgreementOnLine Tplane)
    (Bad := fun sample => ¬ samePointPlanePairLineIntersects (F := F) sample)
    (fun sample hsample =>
      samePointDoubleAccepts_imp_queryAgreementOnLine_or_badGeometry hsample)
  nlinarith

omit [DecidableEq F] in
theorem planePointAgreementSampleProb_eq_pointAgreementFraction {d r : ℕ}
    (Tpoint : (Fin d → F) → F) (g : RS97Encoding F d r) :
    eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
      Tpoint (sample.1.pointAt sample.2) =
        MvPolynomial.eval (sample.1.pointAt sample.2) (g : MvPolynomial (Fin d) F)) =
      pointAgreementFraction Tpoint g := by
  unfold pointAgreementFraction
  exact planePointSample_pointAt_eventProb_eq
    (fun x : Fin d → F => Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F))

omit [DecidableEq F] in
/--
The plane marginal of the plane-point sampler is uniform, so the probability
that a fixed encoding explains the sampled plane is its plane-table support.
-/
theorem planePointSupportSampleProb_eq_encodingSupportFraction {d r : ℕ}
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r) :
    eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
      g.restrictsTo Tplane sample.1) =
      encodingSupportFraction Tplane g := by
  unfold encodingSupportFraction
  let : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
  exact eventProb_prod_fst
    (α := AffPlane F d) (β := Fin 2 → F)
    (fun p : AffPlane F d => g.restrictsTo Tplane p)

omit [Fintype F] [DecidableEq F] in
theorem planePointAccepts_iff_pointAgreement_of_restrictsTo {d r : ℕ}
    {Tpoint : (Fin d → F) → F} {Tplane : AffPlane F d → MvPolynomial (Fin 2) F}
    {sample : AffPlane F d × (Fin 2 → F)} {g : RS97Encoding F d r}
    (hg : g.restrictsTo Tplane sample.1) :
    planePointAccepts Tpoint Tplane sample ↔
      Tpoint (sample.1.pointAt sample.2) =
        MvPolynomial.eval (sample.1.pointAt sample.2) (g : MvPolynomial (Fin d) F) := by
  unfold planePointAccepts
  have hrestr := hg sample.2
  constructor
  · intro hacc
    exact hacc.symm.trans hrestr.symm
  · intro hpoint
    exact hrestr.symm.trans hpoint.symm

omit [DecidableEq F] in
theorem planePointAccepts_and_restrictsTo_prob_le_pointAgreementFraction {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r) :
    eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
      planePointAccepts Tpoint Tplane sample ∧ g.restrictsTo Tplane sample.1) ≤
      pointAgreementFraction Tpoint g := by
  calc
    eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
        planePointAccepts Tpoint Tplane sample ∧ g.restrictsTo Tplane sample.1)
        ≤ eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
            Tpoint (sample.1.pointAt sample.2) =
              MvPolynomial.eval (sample.1.pointAt sample.2)
                (g : MvPolynomial (Fin d) F)) := by
          refine Probability.eventProb_mono ?_
          intro sample hs
          exact (planePointAccepts_iff_pointAgreement_of_restrictsTo hs.2).mp hs.1
    _ = pointAgreementFraction Tpoint g :=
      planePointAgreementSampleProb_eq_pointAgreementFraction Tpoint g

omit [DecidableEq F] in
/--
Overlap bookkeeping for the omitted Theorem 7 reduction: if an encoding explains
many sampled planes and the plane-point test accepts often, then their overlap
is genuine point-table agreement with that encoding.
-/
theorem planePointAcceptProb_add_encodingSupportFraction_sub_one_le_pointAgreementFraction
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r) :
    planePointAcceptProb Tpoint Tplane + encodingSupportFraction Tplane g - 1 ≤
      pointAgreementFraction Tpoint g := by
  let : Nonempty (AffPlane F d × (Fin 2 → F)) :=
    ⟨({ base := fun _ => 0, dir1 := fun _ => 0, dir2 := fun _ => 0 }, fun _ => 0)⟩
  have hinter := eventProb_and_ge_add_sub_one
    (Ω := AffPlane F d × (Fin 2 → F))
    (A := planePointAccepts Tpoint Tplane)
    (B := fun sample : AffPlane F d × (Fin 2 → F) =>
      g.restrictsTo Tplane sample.1)
  calc
    planePointAcceptProb Tpoint Tplane + encodingSupportFraction Tplane g - 1
        = eventProb (planePointAccepts Tpoint Tplane) +
            eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
              g.restrictsTo Tplane sample.1) - 1 := by
          unfold planePointAcceptProb
          rw [planePointSupportSampleProb_eq_encodingSupportFraction Tplane g]
    _ ≤ eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
          planePointAccepts Tpoint Tplane sample ∧
            g.restrictsTo Tplane sample.1) := hinter
    _ ≤ pointAgreementFraction Tpoint g :=
          planePointAccepts_and_restrictsTo_prob_le_pointAgreementFraction Tpoint Tplane g

omit [DecidableEq F] in
/-- Numerical version of the plane-point/support overlap bound. -/
theorem add_sub_one_le_pointAgreementFraction_of_planePointAcceptProb_and_support
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r)
    {gamma delta : ℝ}
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane)
    (hsupport : delta ≤ encodingSupportFraction Tplane g) :
    gamma + delta - 1 ≤ pointAgreementFraction Tpoint g := by
  have hmain :=
    planePointAcceptProb_add_encodingSupportFraction_sub_one_le_pointAgreementFraction
      Tpoint Tplane g
  nlinarith

omit [DecidableEq F] in
/-- Existential version of the plane-point/support overlap bound. -/
theorem exists_pointAgreementFraction_ge_add_sub_one_of_planePointAccept_and_support
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) {gamma delta : ℝ}
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane)
    (hsupport : ∃ g : RS97Encoding F d r, delta ≤ encodingSupportFraction Tplane g) :
    ∃ g : RS97Encoding F d r, gamma + delta - 1 ≤ pointAgreementFraction Tpoint g := by
  rcases hsupport with ⟨g, hg⟩
  exact ⟨g,
    add_sub_one_le_pointAgreementFraction_of_planePointAcceptProb_and_support
      Tpoint Tplane g haccept hg⟩

omit [DecidableEq F] in
theorem planePointAcceptProb_le_sum_pointAgreementFraction_of_extension {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F)
    (A : AffPlane F d → RS97Encoding F d r)
    (hA : ∀ p : AffPlane F d, (A p).restrictsTo Tplane p) :
    planePointAcceptProb Tpoint Tplane ≤
      ∑ g : RS97Encoding F d r, pointAgreementFraction Tpoint g := by
  unfold planePointAcceptProb
  calc
    eventProb (planePointAccepts Tpoint Tplane)
        ≤ eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
            ∃ g : RS97Encoding F d r,
              Tpoint (sample.1.pointAt sample.2) =
                MvPolynomial.eval (sample.1.pointAt sample.2)
                  (g : MvPolynomial (Fin d) F)) := by
          refine Probability.eventProb_mono ?_
          intro sample haccept
          exact ⟨A sample.1,
            (planePointAccepts_iff_pointAgreement_of_restrictsTo (hA sample.1)).mp
              haccept⟩
    _ = eventProb (fun x : Fin d → F =>
          ∃ g : RS97Encoding F d r,
            Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F)) :=
        planePointSample_pointAt_eventProb_eq
          (fun x : Fin d → F =>
            ∃ g : RS97Encoding F d r,
              Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F))
    _ ≤ ∑ g : RS97Encoding F d r, pointAgreementFraction Tpoint g := by
          simpa [pointAgreementFraction] using
            Probability.eventProb_exists_le_sum
              (Ω := Fin d → F) (ι := RS97Encoding F d r)
              (fun g x => Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F))

omit [DecidableEq F] in
/--
If one global encoding restricts to every plane-table entry, plane-point
acceptance is bounded by point agreement with that encoding.
-/
theorem planePointAcceptProb_le_pointAgreementFraction_of_restrictsTo_all {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r)
    (hg : ∀ p : AffPlane F d, g.restrictsTo Tplane p) :
    planePointAcceptProb Tpoint Tplane ≤ pointAgreementFraction Tpoint g := by
  unfold planePointAcceptProb
  calc
    eventProb (planePointAccepts Tpoint Tplane)
        ≤ eventProb (fun sample : AffPlane F d × (Fin 2 → F) =>
            planePointAccepts Tpoint Tplane sample ∧ g.restrictsTo Tplane sample.1) := by
          refine Probability.eventProb_mono ?_
          intro sample hsample
          exact ⟨hsample, hg sample.1⟩
    _ ≤ pointAgreementFraction Tpoint g :=
      planePointAccepts_and_restrictsTo_prob_le_pointAgreementFraction Tpoint Tplane g

omit [DecidableEq F] in
/--
Globally consistent plane tables give the direct, honest-table case of Theorem 7:
if the plane-point test accepts with probability above `gamma`, then the same
global encoding agrees with the point table on at least `gamma` of the domain.
-/
theorem exists_pointAgreementFraction_ge_of_planePointAccept_gt_and_restrictsTo_all
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : AffPlane F d → MvPolynomial (Fin 2) F) (g : RS97Encoding F d r)
    {gamma : ℝ} (hg : ∀ p : AffPlane F d, g.restrictsTo Tplane p)
    (haccept : gamma < planePointAcceptProb Tpoint Tplane) :
    ∃ h : RS97Encoding F d r, gamma ≤ pointAgreementFraction Tpoint h := by
  exact ⟨g, (le_of_lt haccept).trans
    (planePointAcceptProb_le_pointAgreementFraction_of_restrictsTo_all
      Tpoint Tplane g hg)⟩

/-- A line table is low-degree when every line entry has univariate degree `≤ r`. -/
def LineTableDegreeLE {d : ℕ}
    (Tline : AffLine F d → Polynomial F) (r : ℕ) : Prop :=
  ∀ ℓ : AffLine F d, (Tline ℓ).natDegree ≤ r

/-- Line-point acceptance for the classical RS92/ALMSS low-degree test. -/
def linePointAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : AffLine F d → Polynomial F)
    (sample : AffLine F d × F) : Prop :=
  (Tline sample.1).eval sample.2 = Tpoint (sample.1.pointAt sample.2)

/-- Acceptance probability of the line-point test. -/
def linePointAcceptProb {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : AffLine F d → Polynomial F) : ℝ :=
  eventProb (linePointAccepts Tpoint Tline)

/-- A genuine-line table is low-degree when every line entry has degree `≤ r`. -/
def RS97LineTableDegreeLE {d : ℕ}
    (Tline : RS97Line F d → Polynomial F) (r : ℕ) : Prop :=
  ∀ ℓ : RS97Line F d, (Tline ℓ).natDegree ≤ r

/-- Line-point acceptance over the charted nondegenerate-line sampler. -/
def rs97LinePointAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : RS97Line F d → Polynomial F)
    (sample : RS97Line F d × F) : Prop :=
  (Tline sample.1).eval sample.2 = Tpoint ((sample.1 : AffLine F d).pointAt sample.2)

/-- Acceptance probability over nondegenerate line charts. -/
def rs97LinePointAcceptProb {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : RS97Line F d → Polynomial F) : ℝ :=
  eventProb (rs97LinePointAccepts Tpoint Tline)

/-- A geometric-line table is low-degree when every `S₁` entry has degree `≤ r`. -/
def RS97LineSetTableDegreeLE {d : ℕ}
    (Tline : RS97LineSet F d → Polynomial F) (r : ℕ) : Prop :=
  ∀ L : RS97LineSet F d, (Tline L).natDegree ≤ r

/--
Line-point acceptance over the paper's geometric line set `S₁`: sample a
geometric line and then uniform coordinates in its chosen nondegenerate chart.
-/
def rs97LineSetPointAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : RS97LineSet F d → Polynomial F)
    (sample : RS97LineSet F d × F) : Prop :=
  (Tline sample.1).eval sample.2 =
    Tpoint ((sample.1.chart : AffLine F d).pointAt sample.2)

/-- Acceptance probability of the line-point test over geometric paper lines. -/
def rs97LineSetPointAcceptProb {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : RS97LineSet F d → Polynomial F) : ℝ :=
  eventProb (rs97LineSetPointAccepts Tpoint Tline)

/-- The RS97 Claim 3 numerical bound `alpha+ = r/|F| + 1/|F|`. -/
def alphaPlus (r : ℕ) : ℝ :=
  (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)

/-- The paper's `alpha = r/|F|`. -/
def alpha (r : ℕ) : ℝ :=
  (r : ℝ) / (Fintype.card F : ℝ)

/-- The asymptotic RS97 error scale `d * alpha^(1/c)`. -/
def rs97ErrorScale (d r : ℕ) (c : ℝ) : ℝ :=
  (d : ℝ) * Real.rpow (alpha (F := F) r) (1 / c)

/-- The formal RS97 error scale with the Claim-3 additive `1 / |F|` term. -/
def rs97ErrorScalePlus (d r : ℕ) (c : ℝ) : ℝ :=
  (d : ℝ) * Real.rpow (alphaPlus (F := F) r) (1 / c)

omit [Field F] [DecidableEq F] in
lemma alpha_nonneg (r : ℕ) :
    0 ≤ alpha (F := F) r := by
  unfold alpha
  exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg _)

omit [Field F] [DecidableEq F] in
lemma alphaPlus_nonneg (r : ℕ) :
    0 ≤ alphaPlus (F := F) r := by
  unfold alphaPlus
  exact add_nonneg
    (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg _))
    (one_div_nonneg.mpr (Nat.cast_nonneg _))

omit [DecidableEq F] in
lemma inv_card_le_sqrt_alphaPlus (r : ℕ) :
    1 / (Fintype.card F : ℝ) ≤ Real.sqrt (alphaPlus (F := F) r) := by
  let q : ℝ := Fintype.card F
  have hq_pos_nat : 0 < Fintype.card F :=
    Fintype.card_pos_iff.mpr inferInstance
  have hq_pos : 0 < q := by
    simpa [q] using (show (0 : ℝ) < (Fintype.card F : ℝ) from by
      exact_mod_cast hq_pos_nat)
  have hq_ge_one : (1 : ℝ) ≤ q := by
    simpa [q] using (show (1 : ℝ) ≤ (Fintype.card F : ℝ) from by
      exact_mod_cast hq_pos_nat)
  have hinv_nonneg : 0 ≤ 1 / q := by positivity
  have hinv_le_one : 1 / q ≤ 1 := by
    rw [div_le_iff₀ hq_pos]
    nlinarith
  have hinv_sq_le_inv : (1 / q) ^ 2 ≤ 1 / q := by
    nlinarith [hinv_nonneg, hinv_le_one]
  have hinv_le_alpha :
      1 / q ≤ alphaPlus (F := F) r := by
    unfold alphaPlus
    have hr_nonneg : 0 ≤ (r : ℝ) / q := by positivity
    nlinarith
  have hsq : (1 / q) ^ 2 ≤ alphaPlus (F := F) r := by
    exact le_trans hinv_sq_le_inv hinv_le_alpha
  simpa [q] using Real.le_sqrt_of_sq_le hsq

omit [Field F] [DecidableEq F] in
lemma alpha_le_alphaPlus (r : ℕ) :
    alpha (F := F) r ≤ alphaPlus (F := F) r := by
  unfold alpha alphaPlus
  exact le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg _))

lemma one_div_nonneg_of_two_le {c : ℝ} (hc : 2 ≤ c) :
    0 ≤ 1 / c := by
  have hc_pos : 0 < c := by nlinarith
  exact div_nonneg zero_le_one (le_of_lt hc_pos)

omit [Field F] [DecidableEq F] in
lemma rs97ErrorScale_nonneg (d r : ℕ) (c : ℝ) :
    0 ≤ rs97ErrorScale (F := F) d r c := by
  unfold rs97ErrorScale
  exact mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg (alpha_nonneg (F := F) r) _)

omit [Field F] [DecidableEq F] in
lemma rs97ErrorScalePlus_nonneg (d r : ℕ) (c : ℝ) :
    0 ≤ rs97ErrorScalePlus (F := F) d r c := by
  unfold rs97ErrorScalePlus
  exact mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg (alphaPlus_nonneg (F := F) r) _)

omit [DecidableEq F] in
lemma alphaPlus_pos (r : ℕ) :
    0 < alphaPlus (F := F) r := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  unfold alphaPlus
  have h1 : 0 < 1 / (Fintype.card F : ℝ) := by positivity
  have hr : 0 ≤ (r : ℝ) / (Fintype.card F : ℝ) := by positivity
  linarith

omit [DecidableEq F] in
/--
Below the trivial threshold `alphaPlus ≤ 1`, raising the RS97 error-scale
exponent from `2` to `4` only increases the scale, so a bound with exponent `2`
implies the corresponding bound with exponent `4`.
-/
lemma rs97ErrorScalePlus_exp_two_le_exp_four_of_alphaPlus_le_one
    (d r : ℕ) (h : alphaPlus (F := F) r ≤ 1) :
    rs97ErrorScalePlus (F := F) d r 2 ≤ rs97ErrorScalePlus (F := F) d r 4 := by
  unfold rs97ErrorScalePlus
  have hpos : 0 < alphaPlus (F := F) r := alphaPlus_pos (F := F) r
  have hrpow :
      Real.rpow (alphaPlus (F := F) r) (1 / 2) ≤
        Real.rpow (alphaPlus (F := F) r) (1 / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hpos h (by norm_num)
  exact mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg d)

omit [Field F] [DecidableEq F] in
/--
Above the trivial threshold `1 ≤ alphaPlus`, the exponent-`4` RS97 error scale
dominates the dimension, so subtracting it makes any probability-level
conclusion trivial.
-/
lemma cast_dim_le_rs97ErrorScalePlus_four_of_one_le_alphaPlus
    (d r : ℕ) (h : 1 ≤ alphaPlus (F := F) r) :
    (d : ℝ) ≤ rs97ErrorScalePlus (F := F) d r 4 := by
  unfold rs97ErrorScalePlus
  have h1 : 1 ≤ Real.rpow (alphaPlus (F := F) r) (1 / 4) :=
    Real.one_le_rpow h (by norm_num)
  exact le_mul_of_one_le_right (Nat.cast_nonneg d) h1

omit [Field F] [DecidableEq F] in
/--
Nontrivial-regime extraction: once the exponent-`4` loss is strictly below an
acceptance level `gamma ≤ 1`, the trivial threshold is excluded, so
`alphaPlus < 1`.
-/
lemma alphaPlus_lt_one_of_lt_rs97ErrorScalePlus_four
    {d r : ℕ} (hd : 1 ≤ d) {gamma : ℝ} (hgamma : gamma ≤ 1)
    (hlt : 32 * rs97ErrorScalePlus (F := F) d r 4 < gamma) :
    alphaPlus (F := F) r < 1 := by
  by_contra hcon
  push Not at hcon
  have hscale :=
    cast_dim_le_rs97ErrorScalePlus_four_of_one_le_alphaPlus (F := F) d r hcon
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

omit [Field F] [DecidableEq F] in
lemma rs97ErrorScale_three_le_alphaPlus (r : ℕ) {c : ℝ} (hc : 2 ≤ c) :
    rs97ErrorScale (F := F) 3 r c ≤
      3 * Real.rpow (alphaPlus (F := F) r) (1 / c) := by
  unfold rs97ErrorScale
  have hrpow : Real.rpow (alpha (F := F) r) (1 / c) ≤
      Real.rpow (alphaPlus (F := F) r) (1 / c) :=
    Real.rpow_le_rpow (alpha_nonneg (F := F) r) (alpha_le_alphaPlus (F := F) r)
      (one_div_nonneg_of_two_le hc)
  exact mul_le_mul_of_nonneg_left hrpow (by norm_num)

theorem RS97PlaneSet.density_imp_cover_dim3
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      alphaPlus (F := F) r < (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    (r : ℝ) / (Fintype.card F : ℝ) < RS97PlaneSet.coverFraction Y :=
  RS97PlaneSet.density_add_inv_imp_cover_dim3 Y r (by
    simpa [alphaPlus] using hdense)

theorem RS97PlaneSet.density_imp_planeCoverFraction_chartImage_dim3
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      alphaPlus (F := F) r < (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    (r : ℝ) / (Fintype.card F : ℝ) <
      planeCoverFraction (Y.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3)) :=
  RS97PlaneSet.density_add_inv_imp_planeCoverFraction_chartImage_dim3 Y r (by
    simpa [alphaPlus] using hdense)

/-! ## From the RS97 line-point test to the ALMSS strong form

This section converts the geometric line-point test (`rs97LineSetPointAcceptProb`, sampling
geometric lines uniformly) into the ALMSS line oracle test (`PCP.ALMSS.lineFailRate`,
sampling base/direction pairs), then applies `PCP.ALMSS.almss_strong_unconditional`. -/

omit [DecidableEq F] in
/-- The point-agreement fraction is the complement of the ALMSS relative Hamming distance
to the encoding. -/
theorem pointAgreementFraction_eq_one_sub_dist {d r : ℕ}
    (Tpoint : (Fin d → F) → F) (g : RS97Encoding F d r) :
    pointAgreementFraction Tpoint g
      = 1 - PCP.ALMSS.dist Tpoint
          (fun x => MvPolynomial.eval x (g : MvPolynomial (Fin d) F)) := by
  rw [pointAgreementFraction, PCP.ALMSS.dist,
    show (fun x : Fin d → F => Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F))
      = (fun x => ¬ (Tpoint x ≠ MvPolynomial.eval x (g : MvPolynomial (Fin d) F))) from
    funext fun x => propext not_ne_iff.symm]
  exact Probability.eventProb_not_eq_one_sub _

/-- Membership in an affine-line point set (`AffLine.mem_points` in
`PCP.RazSafra.PlaneSetPlanePoint`, which imports this file, states the same fact). -/
private theorem almss_mem_points {d : ℕ} (ℓ : AffLine F d) (y : Fin d → F) :
    y ∈ ℓ.points ↔ ∃ t : F, ℓ.pointAt t = y := by
  simp [AffLine.points, Finset.mem_image]

omit [Fintype F] [DecidableEq F] in
/-- Affine-line membership as span membership (local copy). -/
private theorem almss_mem_iff_span {d : ℕ} (ℓ : AffLine F d) (y : Fin d → F) :
    (∃ t : F, ℓ.pointAt t = y) ↔ y - ℓ.base ∈ F ∙ ℓ.dir := by
  constructor
  · rintro ⟨t, ht⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨t, ?_⟩
    funext i
    have hi := congrFun ht i
    simp only [AffLine.pointAt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    rw [← hi]; ring
  · intro hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨t, ht⟩ := hy
    refine ⟨t, ?_⟩
    funext i
    have hi := congrFun ht i
    simp only [AffLine.pointAt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    rw [hi]; ring

/-- The geometric line (point set) through `x` in nonzero direction `h`. -/
noncomputable def almssLineSet {d : ℕ} (x h : Fin d → F) (hh : h ≠ 0) : RS97LineSet F d :=
  ⟨(⟨x, h⟩ : AffLine F d).points, ⟨⟨⟨x, h⟩, Function.ne_iff.mp hh⟩, rfl⟩⟩

/-- The chart of `almssLineSet x h` admits a base parameter `α` (with `chart.pointAt α = x`)
and a direction scalar `β` (with `β • chart.dir = h`), realigning the chart's
parameterization to the `(x,h)` one. -/
theorem exists_chart_params {d : ℕ} (x h : Fin d → F) (hh : h ≠ 0) :
    ∃ p : F × F, ((almssLineSet x h hh).chart : AffLine F d).pointAt p.1 = x ∧
      p.2 • ((almssLineSet x h hh).chart : AffLine F d).dir = h := by
  set ch := ((almssLineSet x h hh).chart : AffLine F d) with hch
  have hpts : ch.points = (⟨x, h⟩ : AffLine F d).points := (almssLineSet x h hh).chart_points
  have hxmem : ∃ t : F, ch.pointAt t = x := by
    rw [← almss_mem_points, hpts, almss_mem_points]; exact ⟨0, by funext i; simp [AffLine.pointAt]⟩
  have hxhmem : ∃ t : F, ch.pointAt t = x + h := by
    rw [← almss_mem_points, hpts, almss_mem_points]; exact ⟨1, by funext i; simp [AffLine.pointAt]⟩
  obtain ⟨α, hα⟩ := hxmem
  have hx_span : x - ch.base ∈ F ∙ ch.dir := (almss_mem_iff_span ch x).1 ⟨α, hα⟩
  have hxh_span : (x + h) - ch.base ∈ F ∙ ch.dir := (almss_mem_iff_span ch (x + h)).1 hxhmem
  have hh_span : h ∈ F ∙ ch.dir := by
    have hsub : h = ((x + h) - ch.base) - (x - ch.base) := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hsub]; exact (F ∙ ch.dir).sub_mem hxh_span hx_span
  rw [Submodule.mem_span_singleton] at hh_span
  obtain ⟨β, hβ⟩ := hh_span
  exact ⟨(α, β), hα, hβ⟩

/-- The chart base/scale parameters of the line through `(x,h)`. -/
noncomputable def chartParams {d : ℕ} (x h : Fin d → F) (hh : h ≠ 0) : F × F :=
  Classical.choose (exists_chart_params x h hh)

theorem chartParams_spec {d : ℕ} (x h : Fin d → F) (hh : h ≠ 0) :
    ((almssLineSet x h hh).chart : AffLine F d).pointAt (chartParams x h hh).1 = x ∧
      (chartParams x h hh).2 • ((almssLineSet x h hh).chart : AffLine F d).dir = h :=
  Classical.choose_spec (exists_chart_params x h hh)

/-- The direction scale is nonzero (since `h ≠ 0`). -/
theorem chartParams_snd_ne_zero {d : ℕ} (x h : Fin d → F) (hh : h ≠ 0) :
    (chartParams x h hh).2 ≠ 0 := by
  intro h0
  apply hh
  have := (chartParams_spec x h hh).2
  rw [h0, zero_smul] at this
  exact this.symm

/-- The reparameterized line oracle: each line through `(x,h)` (nonzero `h`) gets `Tline`
of its geometric line, composed with the degree-`1` affine reparameterization. -/
noncomputable def lineFailOracle {d : ℕ} (Tline : RS97LineSet F d → Polynomial F) :
    PCP.ALMSS.LineOracle F d :=
  fun p => if hh : p.2 = 0 then 0
    else (Tline (almssLineSet p.1 p.2 hh)).comp
      (Polynomial.C (chartParams p.1 p.2 hh).1
        + Polynomial.C (chartParams p.1 p.2 hh).2 * Polynomial.X)

/-- The reparameterization carries `(x,h)`-parameter `t` to the chart point `x + t·h`. -/
theorem chart_pointAt_reparam {d : ℕ} (x h : Fin d → F) (hh : h ≠ 0) (t : F) :
    ((almssLineSet x h hh).chart : AffLine F d).pointAt
        ((chartParams x h hh).1 + (chartParams x h hh).2 * t)
      = PCP.ALMSS.lineMap x h t := by
  obtain ⟨hα, hβ⟩ := chartParams_spec x h hh
  funext i
  have hαi := congrFun hα i
  have hβi := congrFun hβ i
  simp only [AffLine.pointAt, PCP.ALMSS.lineMap, Pi.smul_apply, smul_eq_mul] at hαi hβi ⊢
  linear_combination hαi + t * hβi

/-- Evaluation of the reparameterized oracle (nonzero direction). -/
theorem lineFailOracle_eval {d : ℕ} (Tline : RS97LineSet F d → Polynomial F)
    (x h : Fin d → F) (hh : h ≠ 0) (t : F) :
    (lineFailOracle Tline (x, h)).eval t
      = (Tline (almssLineSet x h hh)).eval
          ((chartParams x h hh).1 + (chartParams x h hh).2 * t) := by
  rw [lineFailOracle, dite_eq_right hh, Polynomial.eval_comp]
  simp [Polynomial.eval_add, Polynomial.eval_mul]

/-- The reparameterized oracle preserves the degree bound `≤ r`. -/
theorem lineFailOracle_degreeLE {d r : ℕ} (Tline : RS97LineSet F d → Polynomial F)
    (hTdeg : RS97LineSetTableDegreeLE Tline r) :
    PCP.ALMSS.OracleDegreeLE (lineFailOracle Tline) r := by
  intro p
  rw [lineFailOracle]
  split
  · simp
  · rename_i hh
    rw [Polynomial.natDegree_comp]
    have hlin : (Polynomial.C (chartParams p.1 p.2 hh).1
        + Polynomial.C (chartParams p.1 p.2 hh).2 * Polynomial.X).natDegree = 1 := by
      rw [add_comm]
      exact Polynomial.natDegree_linear (chartParams_snd_ne_zero p.1 p.2 hh)
    rw [hlin, mul_one]
    exact hTdeg _

/-- **Per-sample fail-event match.**  For a nonzero direction, the ALMSS oracle failure
at `(x,h,t)` is exactly the geometric reject at `(almssLineSet x h, α+β·t)`. -/
theorem lineFailOracle_fail_iff_reject {d : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : RS97LineSet F d → Polynomial F)
    (x h : Fin d → F) (hh : h ≠ 0) (t : F) :
    ((lineFailOracle Tline (x, h)).eval t ≠ Tpoint (PCP.ALMSS.lineMap x h t))
      ↔ ¬ rs97LineSetPointAccepts Tpoint Tline
          (almssLineSet x h hh, (chartParams x h hh).1 + (chartParams x h hh).2 * t) := by
  rw [lineFailOracle_eval Tline x h hh t, rs97LineSetPointAccepts, chart_pointAt_reparam x h hh t]

/-- Two affine lines have the same point set iff one base lies on the other and their
direction spans agree. -/
private theorem almss_points_eq_iff {d : ℕ} (ℓ m : AffLine F d) :
    ℓ.points = m.points ↔
      ((∃ t : F, m.pointAt t = ℓ.base) ∧ F ∙ ℓ.dir = F ∙ m.dir) := by
  constructor
  · intro hpts
    have hbase : ∃ t : F, m.pointAt t = ℓ.base := by
      rw [← almss_mem_points, ← hpts, almss_mem_points]
      exact ⟨0, by funext i; simp [AffLine.pointAt]⟩
    have hbase_span : ℓ.base - m.base ∈ F ∙ m.dir := (almss_mem_iff_span m ℓ.base).1 hbase
    have hℓdir : ℓ.dir ∈ F ∙ m.dir := by
      have h1 : ∃ t : F, m.pointAt t = ℓ.base + ℓ.dir := by
        rw [← almss_mem_points, ← hpts, almss_mem_points]
        exact ⟨1, by funext i; simp [AffLine.pointAt]⟩
      have h1span : (ℓ.base + ℓ.dir) - m.base ∈ F ∙ m.dir := (almss_mem_iff_span m _).1 h1
      have heq : ℓ.dir = ((ℓ.base + ℓ.dir) - m.base) - (ℓ.base - m.base) := by
        funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]; exact (F ∙ m.dir).sub_mem h1span hbase_span
    have hbase' : ∃ t : F, ℓ.pointAt t = m.base := by
      rw [← almss_mem_points, hpts, almss_mem_points]
      exact ⟨0, by funext i; simp [AffLine.pointAt]⟩
    have hbase_span' : m.base - ℓ.base ∈ F ∙ ℓ.dir := (almss_mem_iff_span ℓ m.base).1 hbase'
    have hmdir : m.dir ∈ F ∙ ℓ.dir := by
      have h1 : ∃ t : F, ℓ.pointAt t = m.base + m.dir := by
        rw [← almss_mem_points, hpts, almss_mem_points]
        exact ⟨1, by funext i; simp [AffLine.pointAt]⟩
      have h1span : (m.base + m.dir) - ℓ.base ∈ F ∙ ℓ.dir := (almss_mem_iff_span ℓ _).1 h1
      have heq : m.dir = ((m.base + m.dir) - ℓ.base) - (m.base - ℓ.base) := by
        funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]; exact (F ∙ ℓ.dir).sub_mem h1span hbase_span'
    refine ⟨hbase, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact hℓdir
    · rw [Submodule.span_singleton_le_iff_mem]; exact hmdir
  · rintro ⟨⟨t0, ht0⟩, hspan⟩
    have hbasem : ℓ.base - m.base ∈ F ∙ m.dir := (almss_mem_iff_span m ℓ.base).1 ⟨t0, ht0⟩
    ext y
    rw [almss_mem_points, almss_mem_points, almss_mem_iff_span ℓ y, almss_mem_iff_span m y, hspan]
    constructor
    · intro hy
      have heq : y - m.base = (y - ℓ.base) + (ℓ.base - m.base) := by
        funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]; exact (F ∙ m.dir).add_mem hy hbasem
    · intro hy
      have heq : y - ℓ.base = (y - m.base) - (ℓ.base - m.base) := by
        funext i; simp only [Pi.sub_apply]; ring
      rw [heq]; exact (F ∙ m.dir).sub_mem hy hbasem

omit [Fintype F] [DecidableEq F] in
/-- Scaling a vector by a nonzero scalar preserves its span. -/
private theorem span_smul_eq {d : ℕ} (c : F) (hc : c ≠ 0) (v : Fin d → F) :
    F ∙ (c • v) = F ∙ v := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- The nonzero vectors spanning the same line as `v ≠ 0` number `|F|-1` (the nonzero
scalar multiples of `v`). -/
private theorem span_filter_card {d : ℕ} (v : Fin d → F) (hv : v ≠ 0) :
    (Finset.univ.filter (fun h : Fin d → F => F ∙ h = F ∙ v)).card = Fintype.card F - 1 := by
  classical
  have himg : Finset.univ.filter (fun h : Fin d → F => F ∙ h = F ∙ v)
      = (Finset.univ.filter (fun c : F => c ≠ 0)).image (fun c => c • v) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hspan
      have hhmem : h ∈ F ∙ v := by rw [← hspan]; exact Submodule.mem_span_singleton_self h
      rw [Submodule.mem_span_singleton] at hhmem
      obtain ⟨c, hc⟩ := hhmem
      refine ⟨c, ?_, hc⟩
      rintro rfl
      rw [zero_smul] at hc
      rw [← hc, Submodule.span_zero_singleton] at hspan
      exact hv (Submodule.span_singleton_eq_bot.mp hspan.symm)
    · rintro ⟨c, hc, rfl⟩
      exact span_smul_eq c hc v
  rw [himg, Finset.card_image_of_injOn (fun a _ b _ hab => smul_left_injective F hv hab),
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- **Geometric fiber count.**  The base/direction pairs `(x,h)` (with `h ≠ 0`) whose line
equals a fixed geometric line `L` number exactly `|F|·(|F|-1)`. -/
private theorem almss_fiber_card {d : ℕ} (L : RS97LineSet F d) :
    Fintype.card {p : (Fin d → F) × (Fin d → F) //
        p.2 ≠ 0 ∧ (⟨p.1, p.2⟩ : AffLine F d).points = L.1}
      = Fintype.card F * (Fintype.card F - 1) := by
  classical
  set ch : AffLine F d := (L.chart : AffLine F d) with hch
  have hchnd : ch.Nondegenerate := (L.chart).2
  have hchpts : ch.points = L.1 := L.chart_points
  have hdir_ne : ch.dir ≠ 0 := by
    obtain ⟨iv, hiv⟩ := hchnd
    intro h0; exact hiv (by rw [h0]; rfl)
  rw [Fintype.card_subtype]
  have hcond : ∀ p : (Fin d → F) × (Fin d → F),
      (p.2 ≠ 0 ∧ (⟨p.1, p.2⟩ : AffLine F d).points = L.1)
        ↔ (p.1 ∈ ch.points ∧ F ∙ p.2 = F ∙ ch.dir) := by
    intro p
    rw [← hchpts]
    constructor
    · rintro ⟨_, hpts⟩
      have hiff := (almss_points_eq_iff (⟨p.1, p.2⟩ : AffLine F d) ch).1 hpts
      exact ⟨by rw [almss_mem_points]; exact hiff.1, hiff.2⟩
    · rintro ⟨hmem, hspan⟩
      have hp2 : p.2 ≠ 0 := by
        intro h0
        rw [h0, Submodule.span_zero_singleton] at hspan
        exact hdir_ne (Submodule.span_singleton_eq_bot.mp hspan.symm)
      refine ⟨hp2, (almss_points_eq_iff (⟨p.1, p.2⟩ : AffLine F d) ch).2 ⟨?_, hspan⟩⟩
      rw [← almss_mem_points]; exact hmem
  rw [Finset.filter_congr (fun p _ => by rw [hcond p])]
  rw [show (Finset.univ.filter (fun p : (Fin d → F) × (Fin d → F) =>
        p.1 ∈ ch.points ∧ F ∙ p.2 = F ∙ ch.dir))
      = ch.points ×ˢ (Finset.univ.filter (fun h : Fin d → F => F ∙ h = F ∙ ch.dir)) from by
    ext p; simp [Finset.mem_product, Finset.mem_filter]]
  rw [Finset.card_product, span_filter_card ch.dir hdir_ne,
    AffLine.points_card_eq_of_nondegenerate ch hchnd]

/-- The fiber map on the nonzero-direction ALMSS samples: each `((x,h),t)` (h≠0) maps to
the geometric line through `(x,h)` and the chart parameter `α+β·t` of `x+t·h`. -/
noncomputable def almssPhi {d : ℕ} :
    {p : ((Fin d → F) × (Fin d → F)) × F // p.1.2 ≠ 0} → RS97LineSet F d × F :=
  fun ω => (almssLineSet ω.1.1.1 ω.1.1.2 ω.2,
    (chartParams ω.1.1.1 ω.1.1.2 ω.2).1 + (chartParams ω.1.1.1 ω.1.1.2 ω.2).2 * ω.1.2)

/-- **Constant fiber count.**  Every `(L,s)` has exactly `|F|·(|F|-1)` preimages under
`almssPhi` (the geometric fiber `|F|(|F|-1)` with the unique `t` solving `α+β·t=s`). -/
theorem almssPhi_fiber_card {d : ℕ} (b : RS97LineSet F d × F) :
    Fintype.card {ω // almssPhi ω = b} = Fintype.card F * (Fintype.card F - 1) := by
  classical
  rw [← almss_fiber_card b.1]
  refine Fintype.card_congr
    { toFun := fun w => ⟨w.1.1.1, w.1.2, ?_⟩
      invFun := fun q => ⟨⟨(q.1,
          (b.2 - (chartParams q.1.1 q.1.2 q.2.1).1) / (chartParams q.1.1 q.1.2 q.2.1).2), q.2.1⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h1 := w.2
    rw [almssPhi, Prod.ext_iff] at h1
    exact congrArg Subtype.val h1.1
  · have hpts := q.2.2
    have hL : almssLineSet q.1.1 q.1.2 q.2.1 = b.1 := Subtype.ext hpts
    rw [almssPhi]
    refine Prod.ext hL ?_
    have hβ := chartParams_snd_ne_zero q.1.1 q.1.2 q.2.1
    field_simp; ring
  · rintro ⟨⟨⟨⟨x, h⟩, t⟩, hp⟩, hΦ⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [almssPhi, Prod.ext_iff] at hΦ
    have ht : (chartParams x h hp).1 + (chartParams x h hp).2 * t = b.2 := hΦ.2
    have hβ := chartParams_snd_ne_zero x h hp
    refine Prod.ext rfl ?_
    show (b.2 - (chartParams x h hp).1) / (chartParams x h hp).2 = t
    rw [div_eq_iff hβ]
    linear_combination -ht
  · rintro ⟨⟨x, h⟩, hp, hpts⟩
    rfl

/-- Restricting an event to a subtype condition: the joint probability over `Ω` is at most
the conditional probability over the `S`-subtype (same numerator, smaller denominator). -/
private theorem eventProb_and_subtype_le {Ω : Type*} [Fintype Ω] (S E : Ω → Prop)
    [DecidablePred S] [DecidablePred E] :
    eventProb (fun ω => E ω ∧ S ω) ≤ eventProb (fun ω : {x // S x} => E ω.1) := by
  classical
  have hcard : Fintype.card {ω : Ω // E ω ∧ S ω} = Fintype.card {ω : {x // S x} // E ω.1} :=
    Fintype.card_congr
      { toFun := fun w => ⟨⟨w.1, w.2.2⟩, w.2.1⟩
        invFun := fun w => ⟨w.1.1, w.2, w.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div,
    ← Fintype.card_subtype, ← Fintype.card_subtype, hcard]
  rcases Nat.eq_zero_or_pos (Fintype.card {x // S x}) with hΩ' | hΩ'
  · have hempty : IsEmpty {x // S x} := Fintype.card_eq_zero_iff.mp hΩ'
    have : Fintype.card {ω : {x // S x} // E ω.1} = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ω => (hempty.false ω.1).elim⟩
    rw [this]; simp
  · have hΩ'le : (Fintype.card {x // S x} : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le _
    have hΩ'pos : (0 : ℝ) < Fintype.card {x // S x} := by exact_mod_cast hΩ'
    apply div_le_div_of_nonneg_left
    · positivity
    · exact hΩ'pos
    · exact hΩ'le

/-- The degenerate-direction atom: a uniform `(base, direction, scalar)` sample has
direction `0` with probability `≤ 1/|K|` (in fact `= 1/|K|^d`). -/
private theorem almss_zero_direction_atom {d : ℕ} (hd : 0 < d) :
    eventProb (fun p : ((Fin d → F) × (Fin d → F)) × F => p.1.2 = 0)
      ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hfib : ∀ v : Fin d → F,
      Fintype.card {p : ((Fin d → F) × (Fin d → F)) × F // p.1.2 = v}
        = Fintype.card ((Fin d → F) × F) := by
    intro v
    refine Fintype.card_congr
      { toFun := fun w => (w.1.1.1, w.1.2)
        invFun := fun q => ⟨((q.1, v), q.2), rfl⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨⟨⟨x, h⟩, t⟩, hw⟩
      simp only at hw
      subst hw
      rfl
    · rintro ⟨x, t⟩
      rfl
  have hcomp := Probability.eventProb_comp_le_of_fiber_card_const
    (fun p : ((Fin d → F) × (Fin d → F)) × F => p.1.2) (fun v => v = 0) hfib
  refine le_trans hcomp ?_
  rw [Probability.eventProb_eq_filter_card_div, ← Fintype.card_subtype]
  have hone : Fintype.card {v : Fin d → F // v = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]; exact ⟨⟨0, rfl⟩, fun w => Subtype.ext w.2⟩
  rw [hone, Nat.cast_one]
  have hcard_le : Fintype.card F ≤ Fintype.card (Fin d → F) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Fintype.card_le_of_injective (fun c => Function.const (Fin d) c)
      Function.const_injective
  apply one_div_le_one_div_of_le
  · exact_mod_cast Fintype.card_pos
  · exact_mod_cast hcard_le

/-- **Sampler transfer (ALMSS/RS92 line-point equivalence).**  A degree-`≤r` line table
yields an ALMSS line oracle whose base/direction failure rate is at most the geometric
reject probability plus the `1/|K|` degenerate-direction atom.

This is the constant-fiber pushforward from the uniform `(base, direction)` sampling to
the uniform geometric-line sampling: for a fixed nondegenerate line `L`, the pairs `(x,h)`
with the line through `x` in direction `h` equal to `L` number exactly `|K|·(|K|-1)`
(`|K|` base points on `L`, `|K|-1` nonzero direction scalings), a constant; the `h=0`
degenerate slice contributes the `1/|K|` atom.  The oracle is `Tline` reparameterized to
the `(x,h)` chart (a degree-`1` affine reparameterization, preserving degree). -/
theorem exists_lineFailOracle {d r : ℕ}
    (Tpoint : (Fin d → F) → F) (Tline : RS97LineSet F d → Polynomial F)
    (hTdeg : RS97LineSetTableDegreeLE Tline r) :
    ∃ B : PCP.ALMSS.LineOracle F d, PCP.ALMSS.OracleDegreeLE B r ∧
      PCP.ALMSS.lineFailRate Tpoint B
        ≤ (1 - rs97LineSetPointAcceptProb Tpoint Tline) + 1 / Fintype.card F := by
  classical
  refine ⟨lineFailOracle Tline, lineFailOracle_degreeLE Tline hTdeg, ?_⟩
  rw [PCP.ALMSS.lineFailRate]
  set failE : (((Fin d → F) × (Fin d → F)) × F) → Prop :=
    fun p => (lineFailOracle Tline p.1).eval p.2 ≠ Tpoint (PCP.ALMSS.lineMap p.1.1 p.1.2 p.2)
    with hfailE
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · -- `d = 0`: `RS97LineSet F 0` is empty, so the acceptance probability is `0`.
    subst hd0
    have hempty : IsEmpty (RS97LineSet F 0 × F) := by
      refine ⟨fun s => ?_⟩
      obtain ⟨ℓ, _⟩ := s.1.2
      obtain ⟨i, _⟩ := ℓ.2
      exact i.elim0
    have hacc0 : rs97LineSetPointAcceptProb Tpoint Tline = 0 := by
      have := hempty
      rw [rs97LineSetPointAcceptProb]
      simp [eventProb, Probability.avg, Finset.univ_eq_empty]
    rw [hacc0]
    have h1 : eventProb failE ≤ 1 := Probability.eventProb_le_one _
    have h2 : (0 : ℝ) ≤ 1 / Fintype.card F := by positivity
    linarith
  · -- `d ≥ 1`: a nondegenerate line exists, so the geometric sample space is nonempty.
    set ℓ0 : AffLine F d := ⟨0, fun i => if i = ⟨0, hd⟩ then 1 else 0⟩ with hℓ0
    have hnd : ℓ0.Nondegenerate := ⟨⟨0, hd⟩, by simp [hℓ0]⟩
    have : Nonempty (RS97LineSet F d × F) :=
      ⟨⟨⟨ℓ0.points, ⟨⟨ℓ0, hnd⟩, rfl⟩⟩, 0⟩⟩
    -- Reject probability `= 1 − accept`.
    have hF : eventProb (fun b => ¬ rs97LineSetPointAccepts Tpoint Tline b)
        = 1 - rs97LineSetPointAcceptProb Tpoint Tline := by
      rw [rs97LineSetPointAcceptProb, Probability.eventProb_not_eq_one_sub]
    -- Split off the `h = 0` atom.
    have hsplit : eventProb failE
        ≤ eventProb (fun p => failE p ∧ p.1.2 ≠ 0)
            + eventProb (fun p : ((Fin d → F) × (Fin d → F)) × F => p.1.2 = 0) := by
      refine le_trans (Probability.eventProb_mono (fun p hp => ?_)) (Probability.eventProb_or_le _ _)
      by_cases h0 : p.1.2 = 0
      · exact Or.inr h0
      · exact Or.inl ⟨hp, h0⟩
    -- Joint `(fail ∧ h≠0)` is at most the conditional over the nondegenerate subtype.
    have hC := eventProb_and_subtype_le
      (fun p : ((Fin d → F) × (Fin d → F)) × F => p.1.2 ≠ 0) failE
    -- The fail event matches the geometric reject event, sample-by-sample.
    have hmatch : eventProb (fun ω : {p : ((Fin d → F) × (Fin d → F)) × F // p.1.2 ≠ 0} =>
            failE ω.1)
        = eventProb (fun ω => ¬ rs97LineSetPointAccepts Tpoint Tline (almssPhi ω)) := by
      congr 1
      funext ω
      rw [eq_iff_iff]
      exact lineFailOracle_fail_iff_reject Tpoint Tline ω.1.1.1 ω.1.1.2 ω.2 ω.1.2
    -- Constant-fiber pushforward to the geometric sampler.
    have hcomp := Probability.eventProb_comp_le_of_fiber_card_const
      almssPhi (fun b => ¬ rs97LineSetPointAccepts Tpoint Tline b) almssPhi_fiber_card
    have hatom := almss_zero_direction_atom (F := F) hd
    calc eventProb failE
        ≤ eventProb (fun p => failE p ∧ p.1.2 ≠ 0)
            + eventProb (fun p : ((Fin d → F) × (Fin d → F)) × F => p.1.2 = 0) := hsplit
      _ ≤ eventProb (fun ω : {p : ((Fin d → F) × (Fin d → F)) × F // p.1.2 ≠ 0} => failE ω.1)
            + 1 / Fintype.card F := by gcongr
      _ = eventProb (fun ω => ¬ rs97LineSetPointAccepts Tpoint Tline (almssPhi ω))
            + 1 / Fintype.card F := by rw [hmatch]
      _ ≤ (1 - rs97LineSetPointAcceptProb Tpoint Tline) + 1 / Fintype.card F := by
            rw [← hF]; gcongr

/-! ## Main theorems of the paper -/

/--
**Theorem 6 (ALMSS line-point low-degree test, as cited by RS97).**

The line-point test has constant soundness: above a universal acceptance
threshold, the point table agrees with some degree-`≤ r` encoding on a fraction
strictly larger than `1/2`.

The field-size hypothesis `A * (r + 1) ^ 3 ≤ |K|` is the explicit ALMSS
condition (`|F| ≥ A(r+1)³`, ALMSS Theorem 45) that RS97's prose statement
suppresses.  Without it the statement is false: for `r = |K| - 1` and `d = 2`
the line table can be exactly honest (acceptance `1`), yet a counting argument
shows most point tables are far from every total-degree-`≤ r` encoding.

The proof constructs a line-failure oracle with `exists_lineFailOracle` and
applies `PCP.ALMSS.almss_strong_unconditional`, retaining the explicit
field-size condition above.
-/
theorem rs97_theorem6_linePoint :
    ∃ (gamma delta : ℝ) (A : ℕ),
      gamma < 1 ∧ (1 / 2 : ℝ) < delta ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (d r : ℕ) (Tpoint : (Fin d → K) → K)
        (Tline : RS97LineSet K d → Polynomial K),
        A * (r + 1) ^ 3 ≤ Fintype.card K →
        RS97LineSetTableDegreeLE Tline r →
        gamma < rs97LineSetPointAcceptProb Tpoint Tline →
        ∃ g : RS97Encoding K d r, delta ≤ pointAgreementFraction Tpoint g := by
  classical
  refine ⟨1 - 1 / 200000, 3 / 4, 200000, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ d r Tpoint Tline hA hTdeg hacc
  obtain ⟨B, hBdeg, hBfail⟩ := exists_lineFailOracle Tpoint Tline hTdeg
  have hcardK : (200000 : ℝ) * ((r : ℝ) + 1) ^ 3 ≤ (Fintype.card K : ℝ) := by exact_mod_cast hA
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hKbig : (200000 : ℝ) ≤ (Fintype.card K : ℝ) := by
    nlinarith [hcardK, hr0, mul_nonneg hr0 hr0, mul_nonneg (mul_nonneg hr0 hr0) hr0]
  have hfield : 100000 * (r + 1) ^ 3 ≤ Fintype.card K :=
    le_trans (by gcongr; norm_num) hA
  have hinvK : (1 : ℝ) / Fintype.card K ≤ 1 / 200000 :=
    one_div_le_one_div_of_le (by norm_num) hKbig
  have hfail : PCP.ALMSS.lineFailRate Tpoint B ≤ 1 / 100000 := by
    have h1 : (1 : ℝ) - rs97LineSetPointAcceptProb Tpoint Tline < 1 / 200000 := by linarith
    calc PCP.ALMSS.lineFailRate Tpoint B
        ≤ (1 - rs97LineSetPointAcceptProb Tpoint Tline) + 1 / Fintype.card K := hBfail
      _ ≤ 1 / 100000 := by linarith
  obtain ⟨g, hgdeg, hgdist⟩ :=
    PCP.ALMSS.almss_strong_unconditional r Tpoint hfield B hBdeg hfail
  refine ⟨⟨g, hgdeg⟩, ?_⟩
  rw [pointAgreementFraction_eq_one_sub_dist]
  have hdle : PCP.ALMSS.dist Tpoint (fun x => MvPolynomial.eval x g)
      ≤ 2 * PCP.ALMSS.lineFailRate Tpoint B := hgdist
  linarith

/-!
The all-dimensional Theorem 10 bootstrap, and the all-dimensional Theorem 9/8/7
consequences that depend on it, are in `PCP.RazSafra.Deferred.GeneralDimension`.
The extended abstract proves the core argument only for `d = 3`, which is the case
treated here and in `PCP.RazSafra.Theorem10Strong`.
-/

/--
**RS97 Claim 3, concrete `F^3` paper-plane statement.**

For a non-edge in the concrete plane-consistency graph on the paper's genuine
plane set `S₂`, the common-neighbour probability is at most
`r/|F| + 1/|F|`.

The finite-geometry input is the two genuine-`S₂` incidence counts above, for
fixed points and fixed directions.
-/
theorem rs97_claim3_planeSet
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    BetaBoundLe (rs97PlaneSetGraphEdge T)
      (alphaPlus (F := F) r) := by
  classical
  intro P Q hnot
  let Traw : AffPlane F 3 → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw T
  have hrawNot :
      ¬ planePairGraphEdge Traw (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) := by
    intro hraw
    exact hnot (rs97PlaneSetGraphEdge_of_planePairGraphEdge_rs97PlaneSetTableAsRaw hraw)
  obtain ⟨_hpq, hinter, _hreject⟩ := not_planePairGraphEdge_iff.mp hrawNot
  obtain ⟨ℓ, hline⟩ := hinter
  obtain ⟨ℓP, ℓQ, hcharts, hbad⟩ :=
    exists_intersectionLineCharts_rs97PlaneSet_badGeometry_le_inv_card (F := F) hline
  have hmain :=
    hTdeg.commonNeighborProb_rs97PlaneSetGraphEdge_le_alpha_add_badGeometry
      hline hcharts hnot
  unfold alphaPlus
  nlinarith

/-- Claim 3 in the geometric-plane incidence-structure form used by Lemma 2. -/
theorem RS97PlaneSetTableDegreeLE.betaBound_rs97PlaneSetTagged_consistencyGraph_le_alphaPlus
    {T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    BetaBoundLe
      (consistencyGraph (rs97PlaneSetIncidenceStructure (F := F) (d := 3))
        (rs97PlaneSetTaggedAgreeLine (F := F) (d := 3)) (rs97PlaneSetTaggedTable T))
      (alphaPlus (F := F) r) := by
  rw [rs97PlaneSetTagged_consistencyGraph_eq_rs97PlaneSetGraphEdge]
  exact rs97_claim3_planeSet T r hTdeg

/--
Claim 3 in the graph-deletion form used by Lemma 2: the off-diagonal
consistency graph is almost transitive on distinct non-edges.  Only distinct
non-edges are constrained.  A `BetaBoundLe` bound for the loopless off-diagonal
graph would also have to hold at the diagonal non-edges `(P, P)`, where the
common-neighbour mass is the neighbourhood mass of `P`, which is large in general.
-/
theorem RS97PlaneSetTableDegreeLE.almostTransitive_offDiag_rs97PlaneSetGraphEdge_le_alphaPlus
    {T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    PCP.Graph.AlmostTransitive
      (fun P Q : RS97PlaneSet F 3 => P ≠ Q ∧ rs97PlaneSetGraphEdge T P Q)
      (alphaPlus (F := F) r) :=
  almostTransitive_offDiag_of_betaBoundLe
    (rs97_claim3_planeSet T r hTdeg)

/--
Lemma 4 for raw affine-plane charts, obtained from the tight reconstruction theorem of
`PCP.RazSafra.Lemma4.TightReconstruction` and restated with an `RS97Encoding`.

This is not the paper's Lemma 4 hypothesis set: `hcover`, `hLDL`, and `hdir`
are explicit reconstruction inputs.
-/
theorem rs97_lemma4_rawChart_of_tightReconstruction
    (Y : Finset (AffPlane F 3)) (T : AffPlane F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hcover : (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Y)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    (hTdeg : ∀ p ∈ Y, (T p).totalDegree ≤ r)
    (hLDL : LowDegreeOnLines (coverValue Y T) r)
    (hdir : ∀ g : MvPolynomial (Fin 3) F, g.totalDegree ≤ 3 * r →
      RealisesOnCover (coverValue Y T) (cliqueCover Y) g →
      (g.totalDegree : ℝ) / (Fintype.card F : ℝ)
        < eventProb (fun v : Fin 3 → F => v ∈ cliqueDirections Y)) :
    ∃! g : RS97Encoding F 3 r, ∀ p ∈ Y, g.restrictsTo T p := by
  obtain ⟨g, hg, hgY, huniq⟩ :=
    rs97_lemma4_existsUnique_tight Y T r hcover hpw hTdeg hLDL hdir
  let G : RS97Encoding F 3 r := ⟨g, hg⟩
  refine ⟨G, ?_, ?_⟩
  · intro p hp
    simpa [G, RS97Encoding.restrictsTo] using hgY p hp
  · intro G' hG'
    apply Subtype.ext
    apply huniq (G' : MvPolynomial (Fin 3) F) G'.property
    intro p hp
    simpa [RS97Encoding.restrictsTo] using hG' p hp

/--
Raw `≤ 2r` interpolant over a normalized large plane-set clique.

The selected rich stacks are genuine plane-set members.  Their tables are first
re-expressed in the canonical `x = a` and `y = b` charts by restricting local
ambient extensions.  Clique agreement transfers through these recharts, the
normalized stack interpolation constructs the raw degree-`≤ 2r` polynomial, and
the result is finally transported back to each plane's original `P.chart` table.

Planes parallel to the selected `y`-stack are propagated directly from the
`x`-stack.  Every other plane is put in the normalized target chart whose first
parameter is the ambient `y` coordinate, so the selected `y = b` intersections
are the vertical chart lines `s = b`.
-/
theorem rs97_lemma4_largePlaneSetClique_interpolant_twoR_of_normalized_stacks
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (S : RS97PlaneSet.RichDirectionStacks Y (r + 1) (2 * r + 1))
    (hDx : S.Dx = RS97PlaneSet.xStackDirection (F := F))
    (hDy : S.Dy = RS97PlaneSet.yStackDirection (F := F)) :
    ∃ Q : MvPolynomial (Fin 3) F,
      Q.totalDegree ≤ 2 * r ∧
        ∀ P ∈ Y, restrictsToPlane Q (P.chart : AffPlane F 3) (T P) := by
  classical
  let Sx : Finset F := RS97PlaneSet.xStackCoordSet S.Xstack
  let Sy : Finset F := RS97PlaneSet.yStackCoordSet S.Ystack
  let Tx : F → MvPolynomial (Fin 2) F := fun a =>
    rs97PlaneSetRechartTable T r hTdeg
      (RS97PlaneSet.xStackPlaneSet (F := F) a) (xStackPlane (F := F) a)
  let Ty : F → MvPolynomial (Fin 2) F := fun b =>
    rs97PlaneSetRechartTable T r hTdeg
      (RS97PlaneSet.yStackPlaneSet (F := F) b) (yStackPlane (F := F) b)
  have hXcard : Sx.card = r + 1 := by
    simpa [Sx] using S.xStackCoordSet_card hDx
  have hSycard : Sy.card = 2 * r + 1 := by
    simpa [Sy] using S.yStackCoordSet_card hDy
  have hSy : 2 * r < Sy.card := by
    rw [hSycard]
    omega
  have hTxdeg : ∀ a ∈ Sx, (Tx a).totalDegree ≤ r := by
    intro a _ha
    exact rs97PlaneSetRechartTable_totalDegree_le T r hTdeg
      (RS97PlaneSet.xStackPlaneSet (F := F) a) (xStackPlane (F := F) a)
  have hTydeg : ∀ b ∈ Sy, (Ty b).totalDegree ≤ r := by
    intro b _hb
    exact rs97PlaneSetRechartTable_totalDegree_le T r hTdeg
      (RS97PlaneSet.yStackPlaneSet (F := F) b) (yStackPlane (F := F) b)
  have hxy : ∀ a ∈ Sx, ∀ b ∈ Sy,
      planesAgreeOnInter (Tx a) (Ty b)
        (xStackPlane (F := F) a) (yStackPlane (F := F) b) := by
    intro a ha b hb
    have hXa : RS97PlaneSet.xStackPlaneSet (F := F) a ∈ Y :=
      S.xStackPlaneSet_mem_of_mem_coordSet hDx (by simpa [Sx] using ha)
    have hYb : RS97PlaneSet.yStackPlaneSet (F := F) b ∈ Y :=
      S.yStackPlaneSet_mem_of_mem_coordSet hDy (by simpa [Sy] using hb)
    have hxpts :
        (xStackPlane (F := F) a).points =
          (RS97PlaneSet.xStackPlaneSet (F := F) a).1 := rfl
    have hypts :
        (yStackPlane (F := F) b).points =
          (RS97PlaneSet.yStackPlaneSet (F := F) b).1 := rfl
    simpa [Tx, Ty] using
      planesAgreeOnInter_rs97PlaneSetRechartTable T r hTdeg hxpts hypts
        (hclique (RS97PlaneSet.xStackPlaneSet (F := F) a) hXa
          (RS97PlaneSet.yStackPlaneSet (F := F) b) hYb)
  refine ⟨verticalStackInterpolant Sx Tx, ?_, ?_⟩
  · exact verticalStackInterpolant_totalDegree_le_two_mul Sx Tx r hXcard hTxdeg
  · intro P hP
    have hPext :
        restrictsToPlane
          ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
            MvPolynomial (Fin 3) F)
          (P.chart : AffPlane F 3) (T P) := by
      simpa [RS97PlaneSet.restrictsTo] using
        rs97PlaneSetLocalExtension_restrictsTo T r hTdeg P
    by_cases hPy : RS97PlaneSet.direction P = RS97PlaneSet.yStackDirection (F := F)
    · let c : F := RS97PlaneSet.yStackCoord P
      let R : MvPolynomial (Fin 2) F :=
        rs97PlaneSetRechartTable T r hTdeg P (yStackPlane (F := F) c)
      have hPeq :
          P = RS97PlaneSet.yStackPlaneSet (F := F) c :=
        RS97PlaneSet.eq_yStackPlaneSet_yStackCoord_of_direction_eq_yStackDirection hPy
      have hyptsP : (yStackPlane (F := F) c).points = P.1 := by
        rw [hPeq]
        rfl
      have hRdeg : R.totalDegree ≤ r :=
        rs97PlaneSetRechartTable_totalDegree_le T r hTdeg P (yStackPlane (F := F) c)
      have hxTarget : ∀ a ∈ Sx,
          planesAgreeOnInter (Tx a) R (xStackPlane (F := F) a)
            (yStackPlane (F := F) c) := by
        intro a ha
        have hXa : RS97PlaneSet.xStackPlaneSet (F := F) a ∈ Y :=
          S.xStackPlaneSet_mem_of_mem_coordSet hDx (by simpa [Sx] using ha)
        have hxpts :
            (xStackPlane (F := F) a).points =
              (RS97PlaneSet.xStackPlaneSet (F := F) a).1 := rfl
        simpa [Tx, R] using
          planesAgreeOnInter_rs97PlaneSetRechartTable T r hTdeg hxpts hyptsP
            (hclique (RS97PlaneSet.xStackPlaneSet (F := F) a) hXa P hP)
      have hQtarget :
          restrictsToPlane (verticalStackInterpolant Sx Tx) (yStackPlane (F := F) c) R :=
        verticalStackInterpolant_restrictsTo_yStackPlane_of_planesAgreeOnInter_xStack
          Sx Tx R r hXcard hRdeg c hxTarget
      have hpoints : (yStackPlane (F := F) c).points = (P.chart : AffPlane F 3).points := by
        rw [hyptsP, ← RS97PlaneSet.chart_points P]
      exact restrictsToPlane_of_restrictsToPlane_rechart
        (P := verticalStackInterpolant Sx Tx)
        (G := ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
          MvPolynomial (Fin 3) F))
        (p := (P.chart : AffPlane F 3)) (p' := yStackPlane (F := F) c) (R := T P)
        (by simpa [R, rs97PlaneSetRechartTable] using hQtarget) hPext hpoints
    · rcases RS97PlaneSet.exists_yCoordinateTargetChart_of_direction_ne_yStack hPy with
        ⟨targetChart, htarget_points, htarget_coord1⟩
      let R : MvPolynomial (Fin 2) F :=
        rs97PlaneSetRechartTable T r hTdeg P targetChart
      have hTargetDeg : R.totalDegree ≤ r :=
        rs97PlaneSetRechartTable_totalDegree_le T r hTdeg P targetChart
      have hyTarget : ∀ b ∈ Sy,
          planesAgreeOnInter (Ty b) R (yStackPlane (F := F) b)
            targetChart := by
        intro b hb
        have hYb : RS97PlaneSet.yStackPlaneSet (F := F) b ∈ Y :=
          S.yStackPlaneSet_mem_of_mem_coordSet hDy (by simpa [Sy] using hb)
        have hypts :
            (yStackPlane (F := F) b).points =
              (RS97PlaneSet.yStackPlaneSet (F := F) b).1 := rfl
        simpa [Ty, R] using
          planesAgreeOnInter_rs97PlaneSetRechartTable T r hTdeg hypts
            htarget_points
            (hclique (RS97PlaneSet.yStackPlaneSet (F := F) b) hYb P hP)
      have hQtarget :
          restrictsToPlane (verticalStackInterpolant Sx Tx) targetChart R :=
        verticalStackInterpolant_restrictsToPlane_of_yStack_intersections_project
          Sx Sy Tx Ty targetChart R r hXcard hTxdeg hTydeg hSy hTargetDeg
          hxy hyTarget (fun b _hb t => htarget_coord1 b t)
      have hpoints : targetChart.points = (P.chart : AffPlane F 3).points := by
        rw [htarget_points, ← RS97PlaneSet.chart_points P]
      exact restrictsToPlane_of_restrictsToPlane_rechart
        (P := verticalStackInterpolant Sx Tx)
        (G := ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
          MvPolynomial (Fin 3) F))
        (p := (P.chart : AffPlane F 3)) (p' := targetChart) (R := T P)
        (by simpa [R, rs97PlaneSetRechartTable] using hQtarget) hPext hpoints

/--
Lemma 4 assembly after the normalized stack construction.

Once the construction has produced a raw ambient interpolant of total degree
`≤ 2*r` restricting to every plane in the clique, the final Schwartz-Zippel
degree-reduction helper upgrades it to a genuine degree-`≤ r` `RS97Encoding`,
provided the clique direction pool beats the `2*r/|F|` threshold.
-/
theorem rs97_lemma4_largePlaneSetClique_exists_of_twoR_interpolant
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (hinterp :
      ∃ g : MvPolynomial (Fin 3) F,
        g.totalDegree ≤ 2 * r ∧
          ∀ P ∈ Y, restrictsToPlane g (P.chart : AffPlane F 3) (T P))
    (hdir_twoR :
      (((2 * r : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
        eventProb (fun v : Fin 3 → F =>
          v ∈ cliqueDirections
            (Y.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3)))) :
    ∃ g : RS97Encoding F 3 r, ∀ P ∈ Y, P.restrictsTo T g := by
  classical
  let Yraw : Finset (AffPlane F 3) :=
    Y.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3)
  let Traw : AffPlane F 3 → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw T
  have hTrawDeg : ∀ p ∈ Yraw, (Traw p).totalDegree ≤ r := by
    intro p _hp
    exact RS97PlaneSetTableDegreeLE.asRaw hTdeg p
  have hpw_raw :
      ∀ p ∈ Yraw, ∀ q ∈ Yraw, planesAgreeOnInter (Traw p) (Traw q) p q := by
    intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨Q, hQ, rfl⟩
    have hPQ : planesAgreeOnInter (T P) (T Q)
        (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) :=
      planesAgreeOnInter_of_rs97PlaneSetGraphEdge (hclique P hP Q hQ)
    simpa [Yraw, Traw, rs97PlaneSetTableAsRaw_apply] using hPQ
  rcases hinterp with ⟨g, hg_twoR, hgY⟩
  have hgYraw : ∀ p ∈ Yraw, restrictsToPlane g p (Traw p) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
    simpa [Yraw, Traw, rs97PlaneSetTableAsRaw_apply] using hgY P hP
  have hg_r : g.totalDegree ≤ r :=
    totalDegree_le_of_twoR_interpolant_restrictsToPlane
      Yraw Traw r hpw_raw hTrawDeg hg_twoR hgYraw (by
        simpa [Yraw] using hdir_twoR)
  let G : RS97Encoding F 3 r := ⟨g, hg_r⟩
  refine ⟨G, ?_⟩
  intro P hP
  exact hgY P hP

/--
Normalized-coordinate Lemma 4 statement.

`rs97_lemma4_largePlaneSetClique_interpolant_twoR_of_normalized_stacks` constructs the
raw interpolant of the lecture-note proof from the two rich coordinate stacks.  This result
then performs the final Schwartz-Zippel degree reduction, assuming the direction pool of the
clique is large enough to force the raw `≤ 2*r` interpolant to have degree `≤ r`.
-/
theorem rs97_lemma4_largePlaneSetClique_exists_of_normalized_stacks
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (S : RS97PlaneSet.RichDirectionStacks Y (r + 1) (2 * r + 1))
    (hDx : S.Dx = RS97PlaneSet.xStackDirection (F := F))
    (hDy : S.Dy = RS97PlaneSet.yStackDirection (F := F))
    (hdir_twoR :
      (((2 * r : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
        eventProb (fun v : Fin 3 → F =>
          v ∈ cliqueDirections
            (Y.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3)))) :
    ∃ g : RS97Encoding F 3 r, ∀ P ∈ Y, P.restrictsTo T g := by
  exact rs97_lemma4_largePlaneSetClique_exists_of_twoR_interpolant
    Y T r hTdeg hclique
    (rs97_lemma4_largePlaneSetClique_interpolant_twoR_of_normalized_stacks
      Y T r hTdeg hclique S hDx hDy)
    hdir_twoR

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.dir1_mem_dirSpan {d : ℕ} (p : AffPlane F d) :
    p.dir1 ∈ p.dirSpan := by
  rw [AffPlane.dirSpan]
  exact Submodule.subset_span (by simp)

omit [Fintype F] [DecidableEq F] in
/--
Independent affine planes in `F³` with distinct direction spans have a common
point.  Since their direction spans span the whole ambient space, the offset
between base points decomposes into one direction from each plane.
-/
theorem AffPlane.exists_common_point_of_indep_of_dirSpan_ne
    {p q : AffPlane F 3} (hp : p.Indep) (hq : q.Indep)
    (hspan : p.dirSpan ≠ q.dirSpan) :
    ∃ x : Fin 3 → F, p.mem x ∧ q.mem x := by
  let s : Submodule F (Fin 3 → F) := p.dirSpan
  let t : Submodule F (Fin 3 → F) := q.dirSpan
  have hs : Module.finrank F s = 2 := p.dirSpan_finrank_eq_of_indep hp
  have ht : Module.finrank F t = 2 := q.dirSpan_finrank_eq_of_indep hq
  have hsup_le : Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) ≤ 3 := by
    have htop := Submodule.finrank_le (s ⊔ t : Submodule F (Fin 3 → F))
    have hV : Module.finrank F (Fin 3 → F) = 3 := by
      rw [Module.finrank_fin_fun]
    rwa [hV] at htop
  have hsup_ge : 2 ≤ Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) := by
    have hle : Module.finrank F s ≤
        Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.finrank_mono le_sup_left
    rwa [hs] at hle
  have hsup_ne_two :
      Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) ≠ 2 := by
    intro hsup
    apply hspan
    have hssup : s = (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hs, hsup])
    have htsup : t = (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [ht, hsup])
    exact hssup.trans htsup.symm
  have hsup_fin : Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) = 3 := by
    omega
  have hsup_top : s ⊔ t = (⊤ : Submodule F (Fin 3 → F)) := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hsup_fin]
    simp
  have hdiff : q.base - p.base ∈ s ⊔ t := by
    rw [hsup_top]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at hdiff
  rcases hdiff with ⟨u, hu, v, hv, huv⟩
  refine ⟨p.base + u, ?_, ?_⟩
  · exact p.mem_of_sub_mem_dirSpan_of_mem p.base_mem (by
      change (p.base + u) - p.base ∈ s
      convert hu using 1
      ext i
      simp [Pi.add_apply, Pi.sub_apply])
  · exact q.mem_of_sub_mem_dirSpan_of_mem q.base_mem (by
      change (p.base + u) - q.base ∈ t
      have hcalc : (p.base + u) - q.base = -v := by
        ext i
        have hi := congrFun huv i
        simp [Pi.add_apply, Pi.sub_apply] at hi
        calc
          ((p.base + u) - q.base) i
              = u i - (q.base i - p.base i) := by
                simp [Pi.add_apply, Pi.sub_apply]
                ring
          _ = u i - (u i + v i) := by rw [← hi]
          _ = (-v) i := by
            change u i - (u i + v i) = -v i
            ring
      rw [hcalc]
      exact t.neg_mem hv)

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.intersectByLine_of_indep_of_dirSpan_ne
    {p q : AffPlane F 3} (hp : p.Indep) (hq : q.Indep)
    (hspan : p.dirSpan ≠ q.dirSpan) :
    p.intersectByLine q := by
  obtain ⟨x, hpx, hqx⟩ :=
    AffPlane.exists_common_point_of_indep_of_dirSpan_ne hp hq hspan
  exact exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne
    hp hq hpx hqx hspan

/--
In the genuine three-dimensional paper plane space, two sampled planes
intersect in a line exactly when their direction classes are different.
-/
theorem chart_intersectByLine_iff_direction_ne_dim3
    (P Q : RS97PlaneSet F 3) :
    (P.chart : AffPlane F 3).intersectByLine (Q.chart : AffPlane F 3) ↔
      RS97PlaneSet.direction P ≠ RS97PlaneSet.direction Q := by
  constructor
  · intro hline hdir
    have hspan : (P.chart : AffPlane F 3).dirSpan =
        (Q.chart : AffPlane F 3).dirSpan :=
      RS97PlaneSet.direction_eq_iff_chart_dirSpan_eq.mp hdir
    have hPQ : P = Q :=
      RS97PlaneSet.eq_of_chart_intersectByLine_of_dirSpan_eq hline hspan
    subst Q
    exact AffPlane.not_intersectByLine_self_of_indep P.chart.property hline
  · intro hdir
    exact AffPlane.intersectByLine_of_indep_of_dirSpan_ne
      P.chart.property Q.chart.property
      (fun hspan => hdir (RS97PlaneSet.direction_eq_of_chart_dirSpan_eq hspan))

/--
The exact Grassmann sampler collision bound for the genuine `d = 3` RS97
plane-pair sampler.  Conditioning on line intersection is the same as
conditioning on distinct direction classes, and the fiber count is dominated by
the square of the uniform density of the selected family.
-/
theorem chart_intersectByLine_mem_pair_conditionalEventProb_le_sq_density_dim3
    (Y : Finset (RS97PlaneSet F 3)) :
    conditionalEventProb
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          pq.1 ∈ Y ∧ pq.2 ∈ Y) ≤
      ((Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) ^ (2 : ℕ) := by
  have hspace :
      (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3)) =
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          RS97PlaneSet.direction pq.1 ≠ RS97PlaneSet.direction pq.2) := by
    funext pq
    exact propext (chart_intersectByLine_iff_direction_ne_dim3 pq.1 pq.2)
  rw [hspace]
  exact RS97PlaneSet.direction_ne_mem_pair_conditionalEventProb_le_sq_density_dim3
    (F := F) Y

omit [Fintype F] [DecidableEq F] in
theorem AffPlane.dir1_mem_right_dirSpan_of_not_intersectByLine_dim3
    {p q : AffPlane F 3} (hp : p.Indep) (hq : q.Indep)
    (hnot : ¬ p.intersectByLine q) :
    p.dir1 ∈ q.dirSpan := by
  by_cases hspan : p.dirSpan = q.dirSpan
  · rw [← hspan]
    exact p.dir1_mem_dirSpan
  · exact False.elim (hnot (AffPlane.intersectByLine_of_indep_of_dirSpan_ne hp hq hspan))

theorem eventProb_RS97PlaneSet_not_intersectByLine_fixed_left_dim3_le_inv_card
    (P : RS97PlaneSet F 3) :
    eventProb (fun Q : RS97PlaneSet F 3 =>
      ¬ (P.chart : AffPlane F 3).intersectByLine (Q.chart : AffPlane F 3)) ≤
        1 / (Fintype.card F : ℝ) := by
  refine (Probability.eventProb_mono ?_).trans
    (eventProb_RS97PlaneSet_dir_mem_dirSpan_le_inv_card (F := F)
      (v := (P.chart : AffPlane F 3).dir1)
      (AffPlane.dir1_ne_zero_of_indep P.chart.property))
  intro Q hnot
  exact AffPlane.dir1_mem_right_dirSpan_of_not_intersectByLine_dim3
    P.chart.property Q.chart.property hnot

theorem eventProb_RS97PlaneSet_not_intersectByLine_dim3_le_inv_card :
    eventProb (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
      ¬ (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3)) ≤
        1 / (Fintype.card F : ℝ) := by
  exact Probability.eventProb_prod_le_of_right_fiber_bound
    (A := RS97PlaneSet F 3) (B := RS97PlaneSet F 3)
    (E := fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
      ¬ (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
    eventProb_RS97PlaneSet_not_intersectByLine_fixed_left_dim3_le_inv_card

theorem eventProb_RS97PlaneSet_not_intersectByLine_dim3_le_sqrt_alphaPlus
    (r : ℕ) :
    eventProb (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
      ¬ (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3)) ≤
        Real.sqrt (alphaPlus (F := F) r) := by
  exact (eventProb_RS97PlaneSet_not_intersectByLine_dim3_le_inv_card (F := F)).trans
    (inv_card_le_sqrt_alphaPlus (F := F) r)

theorem alphaPlus_lt_of_sqrt_lt_RS97PlaneSet_density_dim3
    {Y : Finset (RS97PlaneSet F 3)} {r : ℕ}
    (hlarge :
      Real.sqrt (alphaPlus (F := F) r) <
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) :
    alphaPlus (F := F) r <
      (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) := by
  have hcard_le : Y.card ≤ Fintype.card (RS97PlaneSet F 3) :=
    Finset.card_le_univ Y
  have hcard_le_real :
      (Y.card : ℝ) ≤ (Fintype.card (RS97PlaneSet F 3) : ℝ) := by
    exact_mod_cast hcard_le
  have hden_le_one :
      (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) ≤ 1 := by
    have hN_pos : 0 < (Fintype.card (RS97PlaneSet F 3) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card (RS97PlaneSet F 3))
    rw [div_le_one hN_pos]
    exact hcard_le_real
  have hα_nonneg := alphaPlus_nonneg (F := F) r
  have hsqrt_nonneg : 0 ≤ Real.sqrt (alphaPlus (F := F) r) :=
    Real.sqrt_nonneg _
  have hden_pos :
      0 < (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) :=
    lt_of_le_of_lt hsqrt_nonneg hlarge
  have hsquare :
      (Real.sqrt (alphaPlus (F := F) r)) ^ 2 <
        ((Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) ^ 2 := by
    nlinarith
  have hden_square_le :
      ((Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) ^ 2 ≤
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) := by
    nlinarith
  rw [Real.sq_sqrt hα_nonneg] at hsquare
  nlinarith

/-- Fixed-label collision under the genuine `d = 3` RS97 plane-pair sampler. -/
theorem rs97PlaneSetExtensionLabelPairProb_dim3_le_sq_fraction {r : ℕ}
    (A : RS97PlaneSet F 3 → RS97Encoding F 3 r) (g : RS97Encoding F 3 r) :
    rs97PlaneSetExtensionLabelPairProb A g ≤
      (rs97PlaneSetExtensionLabelClassFraction A g) ^ (2 : ℕ) := by
  classical
  let Y : Finset (RS97PlaneSet F 3) :=
    (Finset.univ : Finset (RS97PlaneSet F 3)).filter (fun P => A P = g)
  have hevent :
      (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          A pq.1 = g ∧ A pq.2 = g) =
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          pq.1 ∈ Y ∧ pq.2 ∈ Y) := by
    funext pq
    simp [Y]
  have hfrac :
      ((Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) =
        rs97PlaneSetExtensionLabelClassFraction A g := by
    unfold rs97PlaneSetExtensionLabelClassFraction
    have heq :
        (fun P : RS97PlaneSet F 3 => A P = g) =
          fun P : RS97PlaneSet F 3 => P ∈ Y := by
      funext P
      simp [Y]
    rw [heq]
    exact (Probability.eventProb_mem_finset Y).symm
  calc
    rs97PlaneSetExtensionLabelPairProb A g
        = conditionalEventProb
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
            (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              pq.1 ∈ Y ∧ pq.2 ∈ Y) := by
          unfold rs97PlaneSetExtensionLabelPairProb
          rw [hevent]
    _ ≤ ((Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)) ^ (2 : ℕ) :=
          chart_intersectByLine_mem_pair_conditionalEventProb_le_sq_density_dim3 Y
    _ = (rs97PlaneSetExtensionLabelClassFraction A g) ^ (2 : ℕ) := by
          rw [hfrac]

theorem rs97PlaneSetExtensionLabelPairMass_dim3_le_collisionMass {r : ℕ}
    (A : RS97PlaneSet F 3 → RS97Encoding F 3 r) (Bad : RS97Encoding F 3 r → Prop) :
    rs97PlaneSetExtensionLabelPairMass A Bad ≤
      rs97PlaneSetExtensionLabelCollisionMass A Bad := by
  classical
  unfold rs97PlaneSetExtensionLabelPairMass rs97PlaneSetExtensionLabelCollisionMass
  refine Finset.sum_le_sum ?_
  intro g _hg
  by_cases hBad : Bad g
  · simp [hBad]
    simpa [pow_two] using rs97PlaneSetExtensionLabelPairProb_dim3_le_sq_fraction A g
  · simp [hBad]

/--
Exact limited-pluralism small-label estimate for the genuine `d = 3`
Grassmann sampler.  It uses the line-intersection sampler collision theorem directly, so
there is no conditioning factor `2`.
-/
theorem rs97_smallLabelPairProb_dim3_le_delta {r : ℕ}
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {delta : ℝ}
    (A : RS97PlaneSet F 3 → RS97Encoding F 3 r)
    (hA : ∀ P : RS97PlaneSet F 3, P.restrictsTo T (A P)) (hdelta : 0 ≤ delta) :
    rs97PlaneSetExtensionSmallLabelPairProb T delta A ≤ delta := by
  classical
  let Bad : RS97Encoding F 3 r → Prop :=
    fun g => ¬ rs97PlaneSetTPermissible T delta g
  have hsmall :
      ∀ g : RS97Encoding F 3 r,
        Bad g → rs97PlaneSetExtensionLabelClassFraction A g < delta := by
    intro g hnot
    exact rs97PlaneSetExtensionLabelClassFraction_lt_of_not_permissible A g hA hnot
  calc
    rs97PlaneSetExtensionSmallLabelPairProb T delta A
        = rs97PlaneSetExtensionLabelPairMass A Bad := by
          simpa [Bad] using rs97PlaneSetExtensionSmallLabelPairProb_eq_labelPairMass T delta A
    _ ≤ rs97PlaneSetExtensionLabelCollisionMass A Bad :=
          rs97PlaneSetExtensionLabelPairMass_dim3_le_collisionMass A Bad
    _ ≤ delta :=
          rs97PlaneSetExtensionLabelCollisionMass_le_of_small A Bad hdelta hsmall

/--
**RS97 limited-pluralism small-label estimate.**

For a `[T,e]` extension, same-label sampled pairs whose common label has
`T`-support below the permissibility threshold have sampled-pair mass at most
twice that threshold.  This is a weakening of the sharper `delta` estimate
`rs97_smallLabelPairProb_dim3_le_delta`.
-/
theorem rs97_smallLabelPairProb_dim3_le_two_delta {r : ℕ}
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {delta : ℝ}
    (A : RS97PlaneSet F 3 → RS97Encoding F 3 r)
    (hA : ∀ P : RS97PlaneSet F 3, P.restrictsTo T (A P)) (hdelta : 0 ≤ delta) :
    rs97PlaneSetExtensionSmallLabelPairProb T delta A ≤ 2 * delta := by
  have hsmall := rs97_smallLabelPairProb_dim3_le_delta T A hA hdelta
  nlinarith

/-
**RS97 Theorem 7, plane-point low-degree test, `d = 3`: proof outline.**

If the plane-point test accepts above the RS97 threshold, the point table agrees
with a degree-`≤ r` encoding on a linear fraction of points.  The extended abstract only
says that this follows from Theorem 8 and omits the precise claim and proof.  The
statement is `rs97_theorem7_dim3` in `PCP.RazSafra.Theorem7Strong`; this note outlines
the argument formalized there.

Notation:

* `Accept` is `rs97PlaneSetPlanePointAcceptProb Tpoint Tplane`.
* `Explained delta` is
  `rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta`.
  A point is counted when it agrees with some `delta`-permissible global
  encoding for the plane table.
* `Bad delta` is
  `rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta`.
  A plane-point sample is bad when it accepts but its plane is not supported by
  any `delta`-permissible global encoding.
* `Imp delta` is `rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta`.

Three ingredients:

1. One-sample decomposition:

   `Accept ≤ Explained delta + Bad delta`

   This is
   `rs97PlaneSetPlanePointAcceptProb_le_pointExplainedByPermissible_add_badAcceptProb`.
   It is linear in the acceptance probability: it does not square `gamma`.

2. Square-root control of bad accepted one-plane mass:

   `Bad delta ≤ sqrt (Imp delta + alphaPlus r)`

   This is
   `rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_impermissible_add_alphaPlus`.
   The square root enters only on the bad residual, not on the whole acceptance
   probability.

3. The strong `d = 3` Theorem 9 bound:

   `Imp delta ≤ 10 * (3 * Real.rpow (alphaPlus r) (1 / 2) + delta)`

   This is `rs97_theorem9_dim3_strong_explicit`.

Together they give

`gamma - sqrt (10 * (3 * Real.rpow (alphaPlus r) (1 / 2) + delta) + alphaPlus r)
  ≤ Explained delta`

whenever `gamma ≤ Accept`.  Choosing for example `delta = theta * gamma^2` and assuming
`gamma` is larger than a sufficiently large constant times
`Real.rpow (alphaPlus r) (1 / 4)`, the explained point mass is `Omega(gamma)`.  This
matches the RS threshold shape, with an absolute exponent `c` such as `4`.

From `Explained delta` to one global encoding:

The generic pigeonhole conversion
`exists_pointAgreementFraction_ge_delta_mul_pointExplainedByPermissibleProb_div_two`
gives a single `g` with point agreement at least `delta * Explained delta / 2`.  With
`delta = Theta(gamma^2)` this yields only `Theta(gamma^3)`, a cubic rather than linear
bound.  The linear bound replaces this step by a centered point-plane incidence
estimate.

One cannot instead show that a single permissible label carries accepted-sample mass
`Omega(gamma)`: that statement is stronger than Theorem 7 and false in general.  In the
degree-`0` color model, if point colors and plane colors are both spread over
`m = 1/gamma` constant encodings, the plane-point test can accept with probability
`gamma` and some color has point agreement `gamma`, so Theorem 7 holds, but each fixed
color contributes only about `gamma^2` accepted plane-point mass.

The fixed-label events and their basic consequences are in
`PCP.RazSafra.PlaneSetPlanePoint`:

* `rs97PlaneSetPlanePointAcceptedByEncoding`
* `rs97PlaneSetPlanePointAcceptedByEncodingProb`
* `rs97PlaneSetPlanePointAcceptedByEncoding_imp_pointAgreement`
* `rs97PlaneSetPlanePointAcceptedByEncodingProb_le_pointAgreementFraction`
* `rs97PlaneSetPlanePointAcceptedByEncodingProb_le_encodingSupportFraction`
* `rs97PlaneSetPlanePointAcceptedByEncodingProb_le_acceptProb`
* `rs97PlaneSetPlanePointSupportedAccepts`
* `rs97PlaneSetPlanePointSupportedAcceptProb`
* `rs97PlaneSetPlanePointAcceptProb_le_supportedAcceptProb_add_badAcceptProb`
* `rs97PlaneSetPlanePointSupportedAcceptProb_le_pointExplainedByPermissibleProb`

The centered-incidence argument in `PCP.RazSafra.Theorem7Strong` uses:

* `rs97PlaneSet_planePoint_incidence_le_mul_add_centeredError_dim3`
* `rs97PlaneSetPlanePointAcceptedByEncodingProb_le_support_mul_pointAgreement_add_error_dim3`
* `rs97PlaneSetPlanePointSupportedAcceptProb_le_two_best_add_incidenceError_dim3`
* `rs97PlaneSetPlanePointAcceptProb_le_two_best_add_incidenceError_add_sqrtError_dim3`
* `rs97_theorem7_dim3_reconstructionFromIncidenceDelta_explicit`

Its steps are:

1. For each permissible encoding `g`, write
   `S_g P := P.restrictsTo Tplane g` and
   `A_g x := Tpoint x = MvPolynomial.eval x g`.  Then
   `rs97PlaneSetPlanePointAcceptedByEncodingProb ... g` is exactly the
   point-plane incidence mass `I(S_g, A_g)`.

2. A point-plane incidence mixing lemma for the genuine `S₂` sampler, in the form of
   the centered finite-variance estimate

   `I(S, A) ≤ μ(S) * μ(A) + sqrt(2*μ(A)) * sqrt(μ(S)/#directions)`.

   Its proof uses the same-point second moment for the through-a-point plane
   density and a centered Cauchy-Schwarz inequality.

3. Support packing of the permissible labels:
   `rs97PlaneSetPermissibleEncodingFinset_support_sum_le_two`.  It uses the
   pairwise support overlap
   `eventProb_rs97PlaneSet_restrictsTo_both_le_degree_div_card` and the
   Plotkin cardinality bound
   `rs97PlaneSetPermissibleEncodingFinset_card_le_two_div_delta` to prove
   `∑ g in L, rs97PlaneSetEncodingSupportFraction Tplane g = O(1)` when
   `(r : ℝ) / |F| ≤ delta^2 / 4`: if `N(P)` counts permissible encodings
   explaining `P`, then `(E N)^2 ≤ E N^2`, while `E N^2` is bounded using the
   pairwise-overlap estimate.

4. Summing the incidence mixing bound over permissible `g`:
   `rs97PlaneSetPlanePointSupportedAcceptProb_le_two_best_add_incidenceError_dim3`.
   The main support-packing term gives `2 * bestPointAgreement`; the variance
   term keeps the `#directions` denominator and is controlled by the
   square-root support envelope.

5. Combining with the one-sample decomposition

   `Accept ≤ SupportedAccept delta + Bad delta`

   and the bad bound

   `Bad delta ≤ sqrt (Imp delta + alphaPlus r)`.

   This is
   `rs97PlaneSetPlanePointAcceptProb_le_two_best_add_incidenceError_add_sqrtError_dim3`
   and the explicit reconstruction criterion
   `rs97_theorem7_dim3_reconstructionFromIncidenceDelta_explicit`.

The final arithmetic in `rs97_theorem7_dim3` chooses `rho = gamma / 10000` and
`delta = 2 * sqrt(alphaPlus)`.  The `delta` choice satisfies the Reed-Muller collision
condition `r/|F| <= delta^2/4`, and the threshold
`10000 * 3 * alphaPlus^(1/4) < gamma` absorbs both the centered-incidence error
and the Theorem 9 bad-plane square-root term.
-/

end

end
end PCP.RazSafra
