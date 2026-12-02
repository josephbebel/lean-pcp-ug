import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Grassmann.Affine.Graph.Conductance

/-!
# Exact affine sheaf gluing over `F₂`

This file proves an abstract linear-algebra gluing theorem for affine cosets of dual functionals.
The setting is:

* an ambient finite-dimensional `F₂`-vector space `X`;
* a family of *affine cosets of dual functionals* `F W ⊆ Module.Dual F₂ W`, indexed by subspaces
  (patches) `W ≤ X`;
* exact inter agreement `res_{W ⊓ W'}(F W) = res_{W ⊓ W'}(F W')`.

We construct a single global affine coset `Γ ⊆ X →ₗ[F₂] F₂` of dual functionals with
`res_W(Γ) = F W` for every patch `W`.

The argument has four steps. The docstrings below call them Lemmas 5.1–5.4; this numbering is
local to the file and does not refer to a published paper:

* Data: `F W = affineCoset (offset W) (dir W)`, with `offset W : Module.Dual F₂ W` and
  `dir W ≤ Module.Dual F₂ W` the direction subspace; the local annihilator is
  `K_W = localAnn W (dir W) ≤ W`, and `dir W = ann(K_W)` (`dir_eq_localAnn`).
* Lemma 5.1 (`map_dir_eq_of_image_affineCoset_eq`, `localAnn_inf_eq_of_image_affineCoset_eq`,
  `PatchAdjacency.offset_eq_at`): inter agreement of affine cosets transfers to the direction
  subspaces and local annihilators, and the offsets agree at common points of the annihilators.
* Lemma 5.2 (`globalK`, `globalK_inf_eq`, `dualAnnihilator_comap_globalK_eq`): a global subspace
  `K ≤ X` with `K ⊓ W = K_W` on every family patch.
* Lemma 5.3 (`globalOffsetMap`): a global offset `f₀ : X*`, extending the local offset values on
  `K`.
* Lemma 5.4 (`map_dualAnnihilator_eq_comap`, `res_globalAffineCoset_eq`): `globalRestrict W` carries
  `K.dualAnnihilator` exactly onto the local annihilator `(comap W.subtype K).dualAnnihilator`, by a
  dimension count (rank–nullity `finrank_map_add_finrank_inf_ker`, the modular law, and the
  annihilator finrank identities); hence `res_W (f₀ + ann K) = (globalRestrict W f₀) + ann(K ⊓ W)`.

Lemmas 5.2 and 5.3 need line-membership and offset independence across patches
(`LineIndependent`, `OffsetIndependent`).  These are derived from a `PatchAdjacency` structure
(`PatchAdjacency.lineIndependent`, `PatchAdjacency.offsetIndependent`) whose field
`PatchAdjacency.connected` asks that any two family patches containing a point `x` be joined by a
walk through patches containing `x` (in applications, connectivity of the Grassmann graph of
patches containing the line `⟨x⟩`).  That connectivity is a hypothesis of this file, not proved
here.  The end-to-end statement is `exists_global_affine_coset_of_patchAdjacency`.

There are two forms of the gluing data: `GlobalAffineSheafData` quantifies over all subspaces `W`
and asks for exact offset equality (`exists_global_affine_coset`); `GlobalAffineSheafDataOn`
quantifies over a patch family and asks for offset agreement modulo the direction, which is what
the construction delivers (`exists_global_affine_coset_on`).

## Implementation notes

We work with the *direction subspace + offset* representation of an affine coset rather than a raw
`Finset`, because the gluing argument is cleanest in that representation.
-/

namespace UniqueGames
section

namespace AffineSheafGluing

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

universe u

instance instFactNatPrimeTwo_affineSheafGluing : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X : Type u} [AddCommGroup X] [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X]

/-- Restriction of a global dual functional `g : X →ₗ 𝔽` to a subspace `W ≤ X`. -/
def globalRestrict (W : Submodule (ZMod 2) X) :
    Module.Dual (ZMod 2) X →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
  LinearMap.dualMap (W.subtype)

@[simp] theorem globalRestrict_apply (W : Submodule (ZMod 2) X)
    (g : Module.Dual (ZMod 2) X) (x : W) : globalRestrict W g x = g x := rfl

/-- Restriction of a functional on `W` to a contained subspace `S ≤ W`. -/
def subRestrict (S W : Submodule (ZMod 2) X) (hSW : S ≤ W) :
    Module.Dual (ZMod 2) W →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
  LinearMap.dualMap (Submodule.inclusion hSW)

@[simp] theorem subRestrict_apply (S W : Submodule (ZMod 2) X) (hSW : S ≤ W)
    (f : Module.Dual (ZMod 2) W) (x : S) :
    subRestrict S W hSW f x = f (Submodule.inclusion hSW x) := rfl

/-! ## Lemma 5.4 core: the dual-annihilator extension lemma

`globalRestrict W` maps the global annihilator `K.dualAnnihilator` *onto* the local annihilator
of `K ⊓ W` (computed as `comap W.subtype K`).  The `≤` direction is `mathlib`'s
`Submodule.dualAnnihilator_map_dualMap_le`.  The `≥` direction is the *extension* statement:
a functional on `W` vanishing on `K ⊓ W` extends to a global functional vanishing on all of `K`.
-/

/-- `globalRestrict W g` vanishes on `comap W.subtype K` whenever `g` vanishes on `K`. -/
theorem map_dualAnnihilator_le_comap
    (K W : Submodule (ZMod 2) X) :
    Submodule.map (globalRestrict W) K.dualAnnihilator ≤
      (Submodule.comap W.subtype K).dualAnnihilator := by
  simpa [globalRestrict] using
    Submodule.dualAnnihilator_map_dualMap_le K (W.subtype)

/-- `globalRestrict W` is surjective: every functional on `W` is the restriction of a global one. -/
theorem globalRestrict_surjective (W : Submodule (ZMod 2) X) :
    Function.Surjective (globalRestrict W) := by
  intro h
  rcases LinearMap.exists_extend h with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  ext x
  have := LinearMap.congr_fun hg x
  simpa [globalRestrict, LinearMap.dualMap_apply'] using this

/-- The kernel of `globalRestrict W` is the annihilator of `W`. -/
theorem ker_globalRestrict (W : Submodule (ZMod 2) X) :
    LinearMap.ker (globalRestrict W) = W.dualAnnihilator := by
  rw [globalRestrict, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    Submodule.range_subtype]

/-- Rank-nullity for the image of a submodule under a linear map (over a finite-dim space). -/
theorem finrank_map_add_finrank_inf_ker
    {Y : Type u} [AddCommGroup Y] [Module (ZMod 2) Y] [FiniteDimensional (ZMod 2) Y]
    (f : X →ₗ[ZMod 2] Y) (A : Submodule (ZMod 2) X) :
    Module.finrank (ZMod 2) (A.map f) +
        Module.finrank (ZMod 2) (A ⊓ LinearMap.ker f : Submodule (ZMod 2) X) =
      Module.finrank (ZMod 2) A := by
  classical
  -- Apply rank-nullity to the restriction `f.domRestrict A : ↥A →ₗ Y`.
  have hrn := (f.domRestrict A).finrank_range_add_finrank_ker
  -- range of the restriction is `A.map f`.
  have hrange : LinearMap.range (f.domRestrict A) = A.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  -- kernel of the restriction is the comap of `A ⊓ ker f` along the inclusion of `A`.
  have hker_le : (A ⊓ LinearMap.ker f) ≤ A := inf_le_left
  have hkereq : LinearMap.ker (f.domRestrict A) =
      Submodule.comap A.subtype (A ⊓ LinearMap.ker f) := by
    ext x
    constructor
    · intro hx
      refine Submodule.mem_comap.mpr ?_
      exact ⟨x.2, by simpa [LinearMap.domRestrict_apply, LinearMap.mem_ker] using hx⟩
    · intro hx
      have := (Submodule.mem_comap.mp hx).2
      simpa [LinearMap.mem_ker, LinearMap.domRestrict_apply] using this
  have hkerfinrank :
      Module.finrank (ZMod 2) (LinearMap.ker (f.domRestrict A)) =
        Module.finrank (ZMod 2) (A ⊓ LinearMap.ker f : Submodule (ZMod 2) X) := by
    rw [hkereq]
    exact (Submodule.comapSubtypeEquivOfLe hker_le).finrank_eq
  rw [hrange, hkerfinrank] at hrn
  simpa using hrn

/-- `finrank (comap W.subtype K) = finrank (W ⊓ K)`. -/
theorem finrank_comap_subtype_eq_inf (K W : Submodule (ZMod 2) X) :
    Module.finrank (ZMod 2) (Submodule.comap W.subtype K) =
      Module.finrank (ZMod 2) (W ⊓ K : Submodule (ZMod 2) X) := by
  have hcomap : Submodule.comap W.subtype K = Submodule.comap W.subtype (W ⊓ K) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_inf]
    have hxW : W.subtype x ∈ W := x.2
    constructor
    · intro hxK; exact ⟨hxW, hxK⟩
    · intro hxKW; exact hxKW.2
  rw [hcomap]
  exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : W ⊓ K ≤ W)).finrank_eq

/-- **Lemma 5.4 image identity.**  `globalRestrict W` carries the global annihilator of `K` exactly
onto the local annihilator of `K ⊓ W`.  The `≤` direction is `map_dualAnnihilator_le_comap`; the
`≥` direction is proved here by a dimension count (rank–nullity, the modular law, and the
annihilator finrank identities). -/
theorem map_dualAnnihilator_eq_comap (K W : Submodule (ZMod 2) X) :
    Submodule.map (globalRestrict W) K.dualAnnihilator =
      (Submodule.comap W.subtype K).dualAnnihilator := by
  classical
  refine Submodule.eq_of_le_of_finrank_le (map_dualAnnihilator_le_comap K W) ?_
  -- It suffices to show the right side has finrank at most that of the left.
  -- We compute both finranks exactly.
  -- finrank of the image:
  have himg :
      Module.finrank (ZMod 2) (Submodule.map (globalRestrict W) K.dualAnnihilator) +
          Module.finrank (ZMod 2)
            (K.dualAnnihilator ⊓ LinearMap.ker (globalRestrict W) :
              Submodule (ZMod 2) (Module.Dual (ZMod 2) X)) =
        Module.finrank (ZMod 2) K.dualAnnihilator :=
    finrank_map_add_finrank_inf_ker (globalRestrict W) K.dualAnnihilator
  rw [ker_globalRestrict W,
    ← Submodule.dualAnnihilator_sup_eq K W] at himg
  -- annihilator finrank identities in `X`:
  have hKann := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := ZMod 2) (V := X) K
  have hKWann :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq (K := ZMod 2) (V := X) (K ⊔ W)
  -- annihilator finrank identity in `W` for the local annihilator:
  have hcomapAnn :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq (K := ZMod 2) (V := W)
      (Submodule.comap W.subtype K)
  -- modular law:
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq K W
  -- comap finrank:
  have hcomap := finrank_comap_subtype_eq_inf K W
  have hinfcomm : Module.finrank (ZMod 2) (W ⊓ K : Submodule (ZMod 2) X) =
      Module.finrank (ZMod 2) (K ⊓ W : Submodule (ZMod 2) X) := by
    rw [inf_comm]
  omega

/-! ## Affine cosets of dual functionals and Lemma 5.4 gluing -/

/-- The affine coset of dual functionals on `Z` with offset `base` and direction `dir`. -/
def affineCoset {K Z : Type*} [Field K] [AddCommGroup Z] [Module K Z]
    (base : Module.Dual K Z) (dir : Submodule K (Module.Dual K Z)) :
    Set (Module.Dual K Z) :=
  {g | g - base ∈ dir}

theorem mem_affineCoset {K Z : Type*} [Field K] [AddCommGroup Z] [Module K Z]
    (base : Module.Dual K Z) (dir : Submodule K (Module.Dual K Z))
    (g : Module.Dual K Z) :
    g ∈ affineCoset base dir ↔ g - base ∈ dir := Iff.rfl

/-- Two offsets differing by a direction element give the same affine coset. -/
theorem affineCoset_eq_of_sub_mem {K Z : Type*} [Field K] [AddCommGroup Z] [Module K Z]
    (b₁ b₂ : Module.Dual K Z) (dir : Submodule K (Module.Dual K Z))
    (hsub : b₁ - b₂ ∈ dir) :
    affineCoset b₁ dir = affineCoset b₂ dir := by
  ext g
  rw [mem_affineCoset, mem_affineCoset]
  constructor
  · intro h
    have : (g - b₁) + (b₁ - b₂) ∈ dir := dir.add_mem h hsub
    simpa using this
  · intro h
    have : (g - b₂) - (b₁ - b₂) ∈ dir := dir.sub_mem h hsub
    simpa using this

/-- A linear map sends an affine coset to the affine coset of the image base by the image direction.
This is the exact image-of-affine-coset identity for the *restriction* map `globalRestrict W`. -/
theorem image_globalRestrict_affineCoset (W : Submodule (ZMod 2) X)
    (base : Module.Dual (ZMod 2) X)
    (dir : Submodule (ZMod 2) (Module.Dual (ZMod 2) X)) :
    globalRestrict W '' affineCoset base dir =
      affineCoset (globalRestrict W base) (dir.map (globalRestrict W)) := by
  classical
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_affineCoset] at hg ⊢
    rw [← map_sub]
    exact Submodule.mem_map_of_mem hg
  · intro hh
    rw [mem_affineCoset] at hh
    rcases hh with ⟨u, hu, hu_eq⟩
    refine ⟨base + u, ?_, ?_⟩
    · rw [mem_affineCoset]; simpa using hu
    · rw [map_add, hu_eq]; abel

/--
**Lemma 5.4 (exact affine sheaf gluing).**

Given a global annihilator subspace `K ≤ X` and a global offset functional `f₀ : Module.Dual 𝔽 X`,
the global affine coset `Γ = affineCoset f₀ K.dualAnnihilator ⊆ Module.Dual 𝔽 X` restricts, on every
patch `W ≤ X`, exactly to the local affine coset of `globalRestrict W f₀` by the local annihilator of
`K ⊓ W`:

`res_W(Γ) = affineCoset (globalRestrict W f₀) (comap W.subtype K).dualAnnihilator`.

So the local direction subspaces `U W = ann(K ⊓ W)` and offsets `globalRestrict W f₀` are
reconstructed exactly from the single global pair `(K, f₀)`.
-/
theorem res_globalAffineCoset_eq (K W : Submodule (ZMod 2) X)
    (f₀ : Module.Dual (ZMod 2) X) :
    globalRestrict W '' affineCoset f₀ K.dualAnnihilator =
      affineCoset (globalRestrict W f₀) (Submodule.comap W.subtype K).dualAnnihilator := by
  rw [image_globalRestrict_affineCoset, map_dualAnnihilator_eq_comap]

/-! ## Lemma 5.1: inter agreement transfers to directions, annihilators, and offsets

If two affine cosets restrict equally to a common subspace `I`, their direction subspaces restrict
equally, and the affine offsets agree on the common annihilator subspace.  These are the inputs
from which Lemmas 5.2 and 5.3 build the global pair `(K, f₀)`. -/

/-- If two affine cosets are nonempty and restrict equally under a linear map `φ`, then their
direction subspaces restrict (map) equally under `φ`. (Lemma 5.1, direction half.) -/
theorem map_dir_eq_of_image_affineCoset_eq
    {Z Z' : Type*} [AddCommGroup Z] [Module (ZMod 2) Z]
    [AddCommGroup Z'] [Module (ZMod 2) Z']
    (φ : Module.Dual (ZMod 2) Z →ₗ[ZMod 2] Module.Dual (ZMod 2) Z')
    (b₁ b₂ : Module.Dual (ZMod 2) Z)
    (d₁ d₂ : Submodule (ZMod 2) (Module.Dual (ZMod 2) Z))
    (h : φ '' affineCoset b₁ d₁ = φ '' affineCoset b₂ d₂) :
    affineCoset (φ b₁) (d₁.map φ) = affineCoset (φ b₂) (d₂.map φ) := by
  classical
  have e1 : φ '' affineCoset b₁ d₁ = affineCoset (φ b₁) (d₁.map φ) := by
    ext h'; constructor
    · rintro ⟨g, hg, rfl⟩; rw [mem_affineCoset] at hg ⊢
      rw [← map_sub]; exact Submodule.mem_map_of_mem hg
    · intro hh'; rw [mem_affineCoset] at hh'
      rcases hh' with ⟨u, hu, hu_eq⟩
      exact ⟨b₁ + u, by rw [mem_affineCoset]; simpa using hu, by rw [map_add, hu_eq]; abel⟩
  have e2 : φ '' affineCoset b₂ d₂ = affineCoset (φ b₂) (d₂.map φ) := by
    ext h'; constructor
    · rintro ⟨g, hg, rfl⟩; rw [mem_affineCoset] at hg ⊢
      rw [← map_sub]; exact Submodule.mem_map_of_mem hg
    · intro hh'; rw [mem_affineCoset] at hh'
      rcases hh' with ⟨u, hu, hu_eq⟩
      exact ⟨b₂ + u, by rw [mem_affineCoset]; simpa using hu, by rw [map_add, hu_eq]; abel⟩
  rw [← e1, ← e2, h]

/-! ## Lemma 5.1 (continued): local annihilator subspaces and their compatibility

For each patch `W` the direction subspace `dir W ≤ Module.Dual 𝔽 W` determines a *local
annihilator* `K_W ≤ W ≤ X`, namely the image in `X` of `(dir W).dualCoannihilator ≤ W`.  We record:

* `localAnn_le`: `K_W ≤ W`;
* `dir_eq_localAnn`: in a finite-dimensional space `dir W = ann(comap W.subtype K_W)` (the dual
  characterization behind `GlobalAffineSheafData.dir_eq`);
* **Lemma 5.1 annihilator half** (`localAnn_inf_eq_of_image_affineCoset_eq`): inter agreement on
  `I = W ⊓ W'` forces `K_W ⊓ I = K_{W'} ⊓ I`.
-/

/-- The local annihilator `K_W ≤ X` of a direction subspace `d ≤ Module.Dual 𝔽 W`: the image in `X`
of the dual-coannihilator `d.dualCoannihilator ≤ W`. -/
def localAnn (W : Submodule (ZMod 2) X)
    (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) : Submodule (ZMod 2) X :=
  Submodule.map W.subtype d.dualCoannihilator

theorem localAnn_le (W : Submodule (ZMod 2) X)
    (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :
    localAnn W d ≤ W := by
  rw [localAnn]
  rintro _ ⟨x, _, rfl⟩
  exact x.2

/-- `comap W.subtype (localAnn W d) = d.dualCoannihilator`: pulling the local annihilator back into
`W` recovers the dual-coannihilator. -/
theorem comap_subtype_localAnn (W : Submodule (ZMod 2) X)
    (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :
    Submodule.comap W.subtype (localAnn W d) = d.dualCoannihilator := by
  rw [localAnn, Submodule.comap_map_eq_of_injective W.subtype_injective]

/-- In a finite-dimensional space the local direction is the annihilator of the (pulled-back) local
annihilator: `dir = ann(comap W.subtype K_W)`.  This is the form needed for
`GlobalAffineSheafData.dir_eq`, using the finite-dimensional double-annihilator identity. -/
theorem dir_eq_localAnn (W : Submodule (ZMod 2) X)
    (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :
    (Submodule.comap W.subtype (localAnn W d)).dualAnnihilator = d := by
  rw [comap_subtype_localAnn]
  exact Subspace.dualCoannihilator_dualAnnihilator_eq

/-- Pulling the local annihilator `K_W` of a direction `d ≤ Dual W` back into a common subspace
`I ≤ W` equals the dual-coannihilator of the *restricted* direction `d.map (subRestrict I W hIW)`.
This is the `K_W ⊓ I = ann_I(res_I U_W)` identity of Lemma 5.1, in `comap`/coannihilator form. -/
theorem comap_inclusion_localAnn (I W : Submodule (ZMod 2) X) (hIW : I ≤ W)
    (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :
    Submodule.comap I.subtype (localAnn W d) =
      (d.map (subRestrict I W hIW)).dualCoannihilator := by
  classical
  ext x
  rw [Submodule.mem_comap, Submodule.mem_dualCoannihilator]
  constructor
  · intro hx ψ hψ
    rw [localAnn, Submodule.mem_map] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    rw [Submodule.mem_map] at hψ
    obtain ⟨φ, hφ, rfl⟩ := hψ
    rw [Submodule.mem_dualCoannihilator] at hw
    have hwval : w = Submodule.inclusion hIW x := by
      apply Subtype.ext
      have : (W.subtype w : X) = (I.subtype x : X) := hwx
      simpa using this
    rw [subRestrict_apply, ← hwval]
    exact hw φ hφ
  · intro hx
    rw [localAnn, Submodule.mem_map]
    refine ⟨Submodule.inclusion hIW x, ?_, rfl⟩
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    have := hx (subRestrict I W hIW φ) (Submodule.mem_map_of_mem hφ)
    rwa [subRestrict_apply] at this

/-- The image of an affine coset under any linear map of dual spaces is the affine coset of the
image offset by the image direction. -/
theorem image_affineCoset_eq {Z Z' : Type*} [AddCommGroup Z] [Module (ZMod 2) Z]
    [AddCommGroup Z'] [Module (ZMod 2) Z']
    (φ : Module.Dual (ZMod 2) Z →ₗ[ZMod 2] Module.Dual (ZMod 2) Z')
    (b : Module.Dual (ZMod 2) Z) (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) Z)) :
    φ '' affineCoset b d = affineCoset (φ b) (d.map φ) := by
  classical
  ext h'; constructor
  · rintro ⟨g, hg, rfl⟩; rw [mem_affineCoset] at hg ⊢
    rw [← map_sub]; exact Submodule.mem_map_of_mem hg
  · intro hh'; rw [mem_affineCoset] at hh'
    rcases hh' with ⟨u, hu, hu_eq⟩
    exact ⟨b + u, by rw [mem_affineCoset]; simpa using hu, by rw [map_add, hu_eq]; abel⟩

/-- An affine coset determines its direction subspace: if `affineCoset b₁ d₁ = affineCoset b₂ d₂`
then `d₁ = d₂`.  (Both cosets are nonempty — they contain their offsets.) -/
theorem dir_eq_of_affineCoset_eq {Z : Type*} [AddCommGroup Z] [Module (ZMod 2) Z]
    (b₁ b₂ : Module.Dual (ZMod 2) Z)
    (d₁ d₂ : Submodule (ZMod 2) (Module.Dual (ZMod 2) Z))
    (h : affineCoset b₁ d₁ = affineCoset b₂ d₂) :
    d₁ = d₂ := by
  classical
  -- `b₁ - b₂ ∈ d₂` since `b₁ ∈ coset₁ = coset₂`.
  have hb₁ : b₁ ∈ affineCoset b₂ d₂ := by
    rw [← h]; rw [mem_affineCoset]; simp
  rw [mem_affineCoset] at hb₁
  apply le_antisymm
  · intro g hg
    have hmem : b₁ + g ∈ affineCoset b₂ d₂ := by
      rw [← h, mem_affineCoset]; simpa using hg
    rw [mem_affineCoset] at hmem
    have : (b₁ + g - b₂) - (b₁ - b₂) ∈ d₂ := d₂.sub_mem hmem hb₁
    simpa using this
  · intro g hg
    have hmem : b₂ + g ∈ affineCoset b₁ d₁ := by
      rw [h, mem_affineCoset]; simpa using hg
    rw [mem_affineCoset] at hmem
    have hb₂ : b₂ - b₁ ∈ d₁ := by
      have : b₂ ∈ affineCoset b₁ d₁ := by
        rw [h, mem_affineCoset]; simp
      rwa [mem_affineCoset] at this
    have : (b₂ + g - b₁) - (b₂ - b₁) ∈ d₁ := d₁.sub_mem hmem hb₂
    simpa using this

/-- `map I.subtype (comap I.subtype K) = K ⊓ I`: realizing the pulled-back subspace back in `X`. -/
theorem map_comap_subtype (I K : Submodule (ZMod 2) X) :
    Submodule.map I.subtype (Submodule.comap I.subtype K) = K ⊓ I := by
  rw [Submodule.map_comap_subtype, inf_comm]

/--
**Lemma 5.1 (annihilator half), `comap` form.**

If two affine cosets `F_W = affineCoset b_W (dir W)` and `F_{W'} = affineCoset b_{W'} (dir W')`
restrict equally to the common subspace `I ≤ W, I ≤ W'`, then the local annihilators pull back
equally into `I`:

`comap I.subtype K_W = comap I.subtype K_{W'}`,  where `K_• = localAnn • (dir •)`.
-/
theorem comap_localAnn_eq_of_image_affineCoset_eq
    (I W W' : Submodule (ZMod 2) X) (hIW : I ≤ W) (hIW' : I ≤ W')
    (bW : Module.Dual (ZMod 2) W) (bW' : Module.Dual (ZMod 2) W')
    (dW : Submodule (ZMod 2) (Module.Dual (ZMod 2) W))
    (dW' : Submodule (ZMod 2) (Module.Dual (ZMod 2) W'))
    (hagree :
      subRestrict I W hIW '' affineCoset bW dW =
        subRestrict I W' hIW' '' affineCoset bW' dW') :
    Submodule.comap I.subtype (localAnn W dW) =
      Submodule.comap I.subtype (localAnn W' dW') := by
  -- Both images are affine cosets; rewrite the agreement into coset form.
  rw [image_affineCoset_eq, image_affineCoset_eq] at hagree
  -- An affine coset determines its direction subspace; extract direction equality.
  have hdireq : dW.map (subRestrict I W hIW) = dW'.map (subRestrict I W' hIW') :=
    dir_eq_of_affineCoset_eq _ _ _ _ hagree
  rw [comap_inclusion_localAnn I W hIW, comap_inclusion_localAnn I W' hIW', hdireq]

/--
**Lemma 5.1 (annihilator half), `⊓` form.**  Under inter agreement, `K_W ⊓ I = K_{W'} ⊓ I`. -/
theorem localAnn_inf_eq_of_image_affineCoset_eq
    (I W W' : Submodule (ZMod 2) X) (hIW : I ≤ W) (hIW' : I ≤ W')
    (bW : Module.Dual (ZMod 2) W) (bW' : Module.Dual (ZMod 2) W')
    (dW : Submodule (ZMod 2) (Module.Dual (ZMod 2) W))
    (dW' : Submodule (ZMod 2) (Module.Dual (ZMod 2) W'))
    (hagree :
      subRestrict I W hIW '' affineCoset bW dW =
        subRestrict I W' hIW' '' affineCoset bW' dW') :
    (localAnn W dW ⊓ I : Submodule (ZMod 2) X) =
      (localAnn W' dW' ⊓ I : Submodule (ZMod 2) X) := by
  rw [← map_comap_subtype I (localAnn W dW), ← map_comap_subtype I (localAnn W' dW'),
    comap_localAnn_eq_of_image_affineCoset_eq I W W' hIW hIW' bW bW' dW dW' hagree]

/-- Local affine-coset sheaf: for each patch `W ≤ X`, an affine coset `F W ⊆ Module.Dual 𝔽 W` of
local dual functionals. -/
structure AffineSheaf where
  /-- The affine offset chosen on each patch. -/
  offset : ∀ W : Submodule (ZMod 2) X, Module.Dual (ZMod 2) W
  /-- The direction subspace on each patch. -/
  dir : ∀ W : Submodule (ZMod 2) X, Submodule (ZMod 2) (Module.Dual (ZMod 2) W)
  /-- The local affine coset `F W`. -/
  coset : ∀ W : Submodule (ZMod 2) X, Set (Module.Dual (ZMod 2) W) :=
    fun W => affineCoset (offset W) (dir W)

/-- Global gluing data realizing an affine sheaf on all subspaces (Lemmas 5.2 and 5.3).

A single global subspace `K` and global offset `f₀` whose restriction to each subspace `W`
reproduces the local offset and whose local annihilator `ann(K ⊓ W)` equals the local direction
`dir W`.
-/
structure GlobalAffineSheafData (S : AffineSheaf (X := X)) where
  /-- The global annihilator subspace `K ≤ X`. -/
  K : Submodule (ZMod 2) X
  /-- The global offset functional `f₀ : Module.Dual 𝔽 X`. -/
  f₀ : Module.Dual (ZMod 2) X
  /-- Local annihilator of `K ⊓ W` matches the local direction `dir W`. -/
  dir_eq : ∀ W : Submodule (ZMod 2) X,
    (Submodule.comap W.subtype K).dualAnnihilator = S.dir W
  /-- The restricted global offset equals the local offset on every patch. -/
  offset_eq : ∀ W : Submodule (ZMod 2) X, globalRestrict W f₀ = S.offset W

/--
**Global affine sheaf gluing (abstract form).**

Given an affine sheaf `S` (the family `F W = affineCoset (offset W) (dir W)`) together with global
gluing data `G` (a global `K` and `f₀` as produced by Lemmas 5.2 and 5.3), the global
affine coset `Γ = affineCoset f₀ K.dualAnnihilator` restricts on every patch `W` exactly to the local
coset `F W = S.coset W`. -/
theorem exists_global_affine_coset (S : AffineSheaf (X := X)) (G : GlobalAffineSheafData S) :
    ∀ W : Submodule (ZMod 2) X,
      globalRestrict W '' affineCoset G.f₀ G.K.dualAnnihilator =
        affineCoset (S.offset W) (S.dir W) := by
  intro W
  rw [res_globalAffineCoset_eq, G.offset_eq W, G.dir_eq W]

/-- Same conclusion phrased against the sheaf's bundled `coset` field, using the default
`coset = affineCoset offset dir`. -/
theorem exists_global_affine_coset' (S : AffineSheaf (X := X)) (G : GlobalAffineSheafData S)
    (hcoset : ∀ W, S.coset W = affineCoset (S.offset W) (S.dir W)) :
    ∀ W : Submodule (ZMod 2) X,
      globalRestrict W '' affineCoset G.f₀ G.K.dualAnnihilator = S.coset W := by
  intro W
  rw [hcoset W]
  exact exists_global_affine_coset S G W

/-- Global gluing data realizing an affine sheaf **on a patch family** (Lemmas 5.2 and 5.3).

Unlike `GlobalAffineSheafData`, the obligations are quantified only over the patches
`W ∈ family`, and the offset obligation is agreement modulo the direction,
`globalRestrict W f₀ - S.offset W ∈ S.dir W`, rather than equality of functionals. This is what
Lemmas 5.2 and 5.3 construct (`exists_globalAffineSheafDataOn`). -/
structure GlobalAffineSheafDataOn (S : AffineSheaf (X := X))
    (family : Set (Submodule (ZMod 2) X)) where
  /-- The global annihilator subspace `K ≤ X`. -/
  K : Submodule (ZMod 2) X
  /-- The global offset functional `f₀ : Module.Dual 𝔽 X`. -/
  f₀ : Module.Dual (ZMod 2) X
  /-- Local annihilator of `K ⊓ W` matches the local direction `dir W`, on the family. -/
  dir_eq : ∀ W ∈ family,
    (Submodule.comap W.subtype K).dualAnnihilator = S.dir W
  /-- The restricted global offset agrees with the local offset modulo the direction, on the
  family. -/
  offset_mem : ∀ W ∈ family, globalRestrict W f₀ - S.offset W ∈ S.dir W

/--
**Global affine sheaf gluing on a patch family (abstract form).**

Given an affine sheaf `S` and family-restricted gluing data `G`, the global affine coset
`Γ = affineCoset f₀ K.dualAnnihilator` restricts on every family patch `W` exactly to the local
coset `F W = affineCoset (offset W) (dir W)`. -/
theorem exists_global_affine_coset_on (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (G : GlobalAffineSheafDataOn S family) :
    ∀ W ∈ family,
      globalRestrict W '' affineCoset G.f₀ G.K.dualAnnihilator =
        affineCoset (S.offset W) (S.dir W) := by
  intro W hW
  rw [res_globalAffineCoset_eq, G.dir_eq W hW]
  exact affineCoset_eq_of_sub_mem _ _ _ (G.offset_mem W hW)

/-! ## Lemma 5.2: assembling the global annihilator subspace `K`

The global subspace `K ≤ X` is built from the local annihilators `K_W = localAnn W (dir W)`
by line-membership propagation along a connected graph of patches containing a fixed
line.  Here we take the two combinatorial consequences of that connectivity argument as
hypotheses:

* `LineIndependent`: for any `x`, membership `x ∈ K_W` is the same across all patches
  `W ∈ family` that contain `x` (connectivity and Lemma 5.1 give this, see
  `PatchAdjacency.lineIndependent` below);
* `TwoPointPatch`: any two points lie in a common patch.

Given these, `K` is constructed as a subspace with `K ⊓ W = K_W` on the family, giving the
`dir_eq` field of the gluing data.  The membership-predicate set is
`{x | x = 0 ∨ ∃ W ∈ family, x ∈ W ∧ x ∈ K_W}`; `LineIndependent` makes the witnessing patch
irrelevant, and `TwoPointPatch` provides a common patch on which to add two members. -/

/-- Local-annihilator family of an affine sheaf: `KW S W = localAnn W (S.dir W) ≤ W`. -/
def sheafLocalAnn (S : AffineSheaf (X := X)) (W : Submodule (ZMod 2) X) :
    Submodule (ZMod 2) X :=
  localAnn W (S.dir W)

theorem sheafLocalAnn_le (S : AffineSheaf (X := X)) (W : Submodule (ZMod 2) X) :
    sheafLocalAnn S W ≤ W :=
  localAnn_le W (S.dir W)

/-- Line-membership independence across patches: for every `x` and family patches `W, W'`
containing `x`, `x ∈ K_W ↔ x ∈ K_{W'}`. This is the hypothesis of Lemma 5.2; it follows from
connectivity by `PatchAdjacency.lineIndependent`. -/
def LineIndependent (S : AffineSheaf (X := X)) (family : Set (Submodule (ZMod 2) X)) : Prop :=
  ∀ x : X, ∀ W ∈ family, ∀ W' ∈ family, x ∈ W → x ∈ W' →
    (x ∈ sheafLocalAnn S W ↔ x ∈ sheafLocalAnn S W')

/-- Two-point patch existence: any two points lie in a common family patch. -/
def TwoPointPatch (family : Set (Submodule (ZMod 2) X)) : Prop :=
  ∀ x y : X, ∃ W ∈ family, x ∈ W ∧ y ∈ W

/-- The membership predicate of the global subspace `K`: `x` is in `K` iff some family patch
containing `x` has `x` in its local annihilator. -/
def globalKMem (S : AffineSheaf (X := X)) (family : Set (Submodule (ZMod 2) X)) (x : X) : Prop :=
  ∃ W ∈ family, x ∈ W ∧ x ∈ sheafLocalAnn S W

/-- Under line independence, the witnessing patch is irrelevant: if `x ∈ W ∈ family` then `x ∈ K`
iff `x ∈ K_W`. -/
theorem globalKMem_iff_of_mem (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) {x : X} {W : Submodule (ZMod 2) X}
    (hW : W ∈ family) (hxW : x ∈ W) :
    globalKMem S family x ↔ x ∈ sheafLocalAnn S W := by
  constructor
  · rintro ⟨W', hW', hxW', hxK'⟩
    exact (hindep x W' hW' W hW hxW' hxW).mp hxK'
  · intro hxK
    exact ⟨W, hW, hxW, hxK⟩

/-- The global subspace `K ≤ X` of Lemma 5.2, built from the line-membership predicate. -/
def globalK (S : AffineSheaf (X := X)) (family : Set (Submodule (ZMod 2) X))
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family) :
    Submodule (ZMod 2) X where
  carrier := {x | globalKMem S family x}
  zero_mem' := by
    obtain ⟨W, hW, hx, _⟩ := htwo 0 0
    exact ⟨W, hW, hx, (sheafLocalAnn S W).zero_mem⟩
  add_mem' := by
    rintro x y hx hy
    obtain ⟨W, hW, hxW, hyW⟩ := htwo x y
    have hxK : x ∈ sheafLocalAnn S W := (globalKMem_iff_of_mem S hindep hW hxW).mp hx
    have hyK : y ∈ sheafLocalAnn S W := (globalKMem_iff_of_mem S hindep hW hyW).mp hy
    exact ⟨W, hW, W.add_mem hxW hyW, (sheafLocalAnn S W).add_mem hxK hyK⟩
  smul_mem' := by
    rintro c x hx
    obtain ⟨W, hW, hxW, hxK⟩ := hx
    exact ⟨W, hW, W.smul_mem c hxW, (sheafLocalAnn S W).smul_mem c hxK⟩

@[simp] theorem mem_globalK (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family) (x : X) :
    x ∈ globalK S family hindep htwo ↔ globalKMem S family x := Iff.rfl

/-- **Lemma 5.2 core identity.**  For every patch `W ∈ family`, `K ⊓ W = K_W`. -/
theorem globalK_inf_eq (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    {W : Submodule (ZMod 2) X} (hW : W ∈ family) :
    (globalK S family hindep htwo ⊓ W : Submodule (ZMod 2) X) = sheafLocalAnn S W := by
  apply le_antisymm
  · rintro x ⟨hxK, hxW⟩
    exact (globalKMem_iff_of_mem S hindep hW hxW).mp hxK
  · intro x hxK
    have hxW : x ∈ W := sheafLocalAnn_le S W hxK
    exact ⟨(globalKMem_iff_of_mem S hindep hW hxW).mpr hxK, hxW⟩

/-- `comap W.subtype (globalK …) = (S.dir W).dualCoannihilator`: the pulled-back global annihilator
on a patch recovers the local dual-coannihilator. -/
theorem comap_subtype_globalK (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    {W : Submodule (ZMod 2) X} (hW : W ∈ family) :
    Submodule.comap W.subtype (globalK S family hindep htwo) = (S.dir W).dualCoannihilator := by
  have hinf : (globalK S family hindep htwo ⊓ W : Submodule (ZMod 2) X) = sheafLocalAnn S W :=
    globalK_inf_eq S hindep htwo hW
  -- comap W.subtype K = comap W.subtype (K ⊓ W) (since the image lies in W).
  have hcomap : Submodule.comap W.subtype (globalK S family hindep htwo) =
      Submodule.comap W.subtype (globalK S family hindep htwo ⊓ W) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_inf]
    have hxW : W.subtype x ∈ W := x.2
    exact ⟨fun h => ⟨h, hxW⟩, fun h => h.1⟩
  rw [hcomap, hinf, sheafLocalAnn, comap_subtype_localAnn]

/-- **Lemma 5.2 ⟹ `dir_eq`.**  The global `K` reproduces every local direction:
`ann(comap W.subtype K) = dir W` for `W ∈ family`. -/
theorem dualAnnihilator_comap_globalK_eq (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    {W : Submodule (ZMod 2) X} (hW : W ∈ family) :
    (Submodule.comap W.subtype (globalK S family hindep htwo)).dualAnnihilator = S.dir W := by
  rw [comap_subtype_globalK S hindep htwo hW]
  exact Subspace.dualCoannihilator_dualAnnihilator_eq

/-! ## Lemma 5.3: assembling the global offset functional `f₀`

Define `c : K → 𝔽` by `c(x) = offset_W(x)` for any family patch `W ∋ x`, well-defined
by the offset half of Lemma 5.1 (offsets agree at a common point across patches).  We take that
output as the hypothesis `OffsetIndependent`, build the linear map `c` (using `TwoPointPatch` for
additivity), and extend it to a global `f₀ : X*` with `LinearMap.exists_extend`. -/

/-- Offset-value independence across patches: at a common point `x ∈ W ∩ W'` lying in *both* local
annihilators, the two local offsets agree.  This is the offset half of Lemma 5.1, the input to
Lemma 5.3. -/
def OffsetIndependent (S : AffineSheaf (X := X)) (family : Set (Submodule (ZMod 2) X)) : Prop :=
  ∀ x : X, ∀ W (_ : W ∈ family) (hxW : x ∈ W), ∀ W' (_ : W' ∈ family) (hxW' : x ∈ W'),
    x ∈ sheafLocalAnn S W → x ∈ sheafLocalAnn S W' →
      S.offset W ⟨x, hxW⟩ = S.offset W' ⟨x, hxW'⟩

/-- The raw global-offset value at a point `x ∈ K`: `offset_W(x)` for the chosen witnessing patch. -/
def globalOffsetVal (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    (x : globalK S family hindep htwo) : ZMod 2 :=
  S.offset (Classical.choose x.2) ⟨x.1, (Classical.choose_spec x.2).2.1⟩

/-- Under `OffsetIndependent`, the global-offset value can be computed on *any* family patch
`W ∋ x` with `x ∈ K_W`, not just the chosen witness. -/
theorem globalOffsetVal_eq_on (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    (hoff : OffsetIndependent S family)
    (x : globalK S family hindep htwo) {W : Submodule (ZMod 2) X}
    (hW : W ∈ family) (hxW : x.1 ∈ W) :
    globalOffsetVal S hindep htwo x = S.offset W ⟨x.1, hxW⟩ := by
  have hspec := Classical.choose_spec x.2
  have hxKchoice : x.1 ∈ sheafLocalAnn S (Classical.choose x.2) := hspec.2.2
  have hxKW : x.1 ∈ sheafLocalAnn S W :=
    (hindep x.1 (Classical.choose x.2) hspec.1 W hW hspec.2.1 hxW).mp hxKchoice
  exact hoff x.1 (Classical.choose x.2) hspec.1 hspec.2.1 W hW hxW hxKchoice hxKW

/-- Additivity of the global-offset value on `K`. -/
theorem globalOffsetVal_add (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    (hoff : OffsetIndependent S family)
    (x y : globalK S family hindep htwo) :
    globalOffsetVal S hindep htwo (x + y) =
      globalOffsetVal S hindep htwo x + globalOffsetVal S hindep htwo y := by
  obtain ⟨W, hW, hxW, hyW⟩ := htwo x.1 y.1
  have hxyW : (x + y).1 ∈ W := W.add_mem hxW hyW
  rw [globalOffsetVal_eq_on S hindep htwo hoff (x + y) hW hxyW,
    globalOffsetVal_eq_on S hindep htwo hoff x hW hxW,
    globalOffsetVal_eq_on S hindep htwo hoff y hW hyW]
  have : (⟨(x + y).1, hxyW⟩ : W) = ⟨x.1, hxW⟩ + ⟨y.1, hyW⟩ := by
    apply Subtype.ext; rfl
  rw [this, map_add]

/-- Scalar compatibility of the global-offset value on `K`. -/
theorem globalOffsetVal_smul (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    (hoff : OffsetIndependent S family)
    (c : ZMod 2) (x : globalK S family hindep htwo) :
    globalOffsetVal S hindep htwo (c • x) = c • globalOffsetVal S hindep htwo x := by
  obtain ⟨W, hW, hxW, _⟩ := htwo x.1 x.1
  have hcxW : (c • x).1 ∈ W := W.smul_mem c hxW
  rw [globalOffsetVal_eq_on S hindep htwo hoff (c • x) hW hcxW,
    globalOffsetVal_eq_on S hindep htwo hoff x hW hxW]
  have : (⟨(c • x).1, hcxW⟩ : W) = c • ⟨x.1, hxW⟩ := by
    apply Subtype.ext; rfl
  rw [this, map_smul]

/-- The global offset linear map `c : K → 𝔽` of Lemma 5.3, assembled from `globalOffsetVal`. -/
def globalOffsetMap (S : AffineSheaf (X := X)) {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    (hoff : OffsetIndependent S family) :
    Module.Dual (ZMod 2) (globalK S family hindep htwo) where
  toFun := globalOffsetVal S hindep htwo
  map_add' := globalOffsetVal_add S hindep htwo hoff
  map_smul' := globalOffsetVal_smul S hindep htwo hoff

@[simp] theorem globalOffsetMap_apply (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    (hoff : OffsetIndependent S family) (x : globalK S family hindep htwo) :
    globalOffsetMap S hindep htwo hoff x = globalOffsetVal S hindep htwo x := rfl

/-! ## Deriving line and offset independence from connectivity

We now relate `LineIndependent`/`OffsetIndependent` to inter agreement on adjacent patches.  The
single per-edge step follows from Lemma 5.1: inter agreement on `I = W ⊓ W'` plus `x ∈ I` yields
`x ∈ K_W ↔ x ∈ K_W'` and (when `x` is in both) `offset_W(x) = offset_{W'}(x)`.  Propagating this
along walks uses the connectivity field `PatchAdjacency.connected`, which is assumed here, not
proved. -/

/-- Membership in `localAnn W d ⊓ I` for a point `x ∈ I` is just membership in `localAnn W d`. -/
theorem mem_localAnn_iff_mem_inf (I W : Submodule (ZMod 2) X)
    (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) {x : X} (hxI : x ∈ I) :
    x ∈ localAnn W d ↔ x ∈ (localAnn W d ⊓ I : Submodule (ZMod 2) X) := by
  rw [Submodule.mem_inf]
  exact ⟨fun h => ⟨h, hxI⟩, fun h => h.1⟩

/-- **Lemma 5.1 ⟹ per-edge line independence.**  Inter agreement on `I = W ⊓ W'` makes
`x ∈ K_W ↔ x ∈ K_{W'}` for any `x ∈ I`. -/
theorem line_mem_iff_of_image_affineCoset_eq
    (I W W' : Submodule (ZMod 2) X) (hIW : I ≤ W) (hIW' : I ≤ W')
    (bW : Module.Dual (ZMod 2) W) (bW' : Module.Dual (ZMod 2) W')
    (dW : Submodule (ZMod 2) (Module.Dual (ZMod 2) W))
    (dW' : Submodule (ZMod 2) (Module.Dual (ZMod 2) W'))
    (hagree :
      subRestrict I W hIW '' affineCoset bW dW =
        subRestrict I W' hIW' '' affineCoset bW' dW')
    {x : X} (hxI : x ∈ I) :
    x ∈ localAnn W dW ↔ x ∈ localAnn W' dW' := by
  rw [mem_localAnn_iff_mem_inf I W dW hxI, mem_localAnn_iff_mem_inf I W' dW' hxI,
    localAnn_inf_eq_of_image_affineCoset_eq I W W' hIW hIW' bW bW' dW dW' hagree]

/-- Patch-graph connectivity data for an affine sheaf (the input to Lemmas 5.2 and 5.3).

`adj` is an adjacency relation on family patches (in applications, Grassmann adjacency).
`mem_left`/`mem_right` say edges stay in the family; `agree` is exact inter agreement on each
edge's intersection.  `connected` is the Grassmann connectivity fact, assumed here: any two family
patches containing a common point `x` are joined by an adjacency walk passing only through patches
that all contain `x` (connectivity of the graph of patches containing the fixed line `⟨x⟩`). -/
structure PatchAdjacency (S : AffineSheaf (X := X)) (family : Set (Submodule (ZMod 2) X)) where
  /-- The family adjacency relation (Grassmann edge). -/
  adj : Submodule (ZMod 2) X → Submodule (ZMod 2) X → Prop
  /-- Left endpoint of an edge is in the family. -/
  mem_left : ∀ {W W'}, adj W W' → W ∈ family
  /-- Right endpoint of an edge is in the family. -/
  mem_right : ∀ {W W'}, adj W W' → W' ∈ family
  /-- Exact inter agreement on each edge's intersection `I = W ⊓ W'`. -/
  agree : ∀ {W W'}, adj W W' →
    subRestrict (W ⊓ W') W inf_le_left '' affineCoset (S.offset W) (S.dir W) =
      subRestrict (W ⊓ W') W' inf_le_right '' affineCoset (S.offset W') (S.dir W')
  /-- Connectivity through patches containing a fixed point `x`. -/
  connected : ∀ (x : X) (W W' : Submodule (ZMod 2) X),
    W ∈ family → W' ∈ family → x ∈ W → x ∈ W' →
    Grassmann.Affine.FiniteGraph.Walk (fun A B => adj A B ∧ x ∈ A ∧ x ∈ B) W W'

/-- Membership `x ∈ localAnn W d` (with `x ∈ W`) means every functional in `d` vanishes at `x`. -/
theorem mem_localAnn_apply_eq_zero (W : Submodule (ZMod 2) X)
    (d : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) {x : X} (hxW : x ∈ W)
    (hxK : x ∈ localAnn W d) {ψ : Module.Dual (ZMod 2) W} (hψ : ψ ∈ d) :
    ψ ⟨x, hxW⟩ = 0 := by
  rw [localAnn, Submodule.mem_map] at hxK
  obtain ⟨w, hw, hwx⟩ := hxK
  rw [Submodule.mem_dualCoannihilator] at hw
  have hweq : w = ⟨x, hxW⟩ := by
    apply Subtype.ext
    have : (W.subtype w : X) = x := hwx
    simpa using this
  rw [← hweq]
  exact hw ψ hψ

/-- Any functional in the local affine coset `F_W = affineCoset (offset W) (dir W)` agrees with the
offset at a point `x ∈ K_W`. -/
theorem eval_eq_offset_of_mem_localAnn (S : AffineSheaf (X := X)) (W : Submodule (ZMod 2) X)
    {f : Module.Dual (ZMod 2) W} (hf : f ∈ affineCoset (S.offset W) (S.dir W))
    {x : X} (hxW : x ∈ W) (hxK : x ∈ sheafLocalAnn S W) :
    f ⟨x, hxW⟩ = S.offset W ⟨x, hxW⟩ := by
  rw [mem_affineCoset] at hf
  have hzero : (f - S.offset W) ⟨x, hxW⟩ = 0 :=
    mem_localAnn_apply_eq_zero W (S.dir W) hxW hxK hf
  have hsub : f ⟨x, hxW⟩ - S.offset W ⟨x, hxW⟩ = 0 := by
    simpa using hzero
  exact sub_eq_zero.mp hsub

/-- Per-edge line-membership equivalence from the `PatchAdjacency` agreement and `x ∈ W ⊓ W'`. -/
theorem PatchAdjacency.line_mem_iff (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (P : PatchAdjacency S family)
    {W W' : Submodule (ZMod 2) X} (hadj : P.adj W W') {x : X} (hxW : x ∈ W) (hxW' : x ∈ W') :
    x ∈ sheafLocalAnn S W ↔ x ∈ sheafLocalAnn S W' := by
  have hxI : x ∈ (W ⊓ W' : Submodule (ZMod 2) X) := ⟨hxW, hxW'⟩
  exact line_mem_iff_of_image_affineCoset_eq (W ⊓ W') W W' inf_le_left inf_le_right
    (S.offset W) (S.offset W') (S.dir W) (S.dir W') (P.agree hadj) hxI

/-- Line-membership equivalence propagates along a point-preserving adjacency walk. -/
theorem PatchAdjacency.line_mem_iff_of_walk (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (P : PatchAdjacency S family)
    {x : X} {W W' : Submodule (ZMod 2) X}
    (w : Grassmann.Affine.FiniteGraph.Walk (fun A B => P.adj A B ∧ x ∈ A ∧ x ∈ B) W W') :
    (x ∈ sheafLocalAnn S W ↔ x ∈ sheafLocalAnn S W') := by
  induction w with
  | nil A => exact Iff.rfl
  | cons hstep _ ih =>
      obtain ⟨hadj, hxA, hxB⟩ := hstep
      exact (P.line_mem_iff S hadj hxA hxB).trans ih

/-- **`LineIndependent` from connectivity.**  The `PatchAdjacency` connectivity
yields line-membership independence across the whole family. -/
theorem PatchAdjacency.lineIndependent (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (P : PatchAdjacency S family) :
    LineIndependent S family := by
  intro x W hW W' hW' hxW hxW'
  exact P.line_mem_iff_of_walk S (P.connected x W W' hW hW' hxW hxW')

/-- Per-edge offset agreement at a common point from the `PatchAdjacency` agreement. -/
theorem PatchAdjacency.offset_eq_at (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (P : PatchAdjacency S family)
    {W W' : Submodule (ZMod 2) X} (hadj : P.adj W W') {x : X} (hxW : x ∈ W) (hxW' : x ∈ W')
    (hxKW' : x ∈ sheafLocalAnn S W') :
    S.offset W ⟨x, hxW⟩ = S.offset W' ⟨x, hxW'⟩ := by
  classical
  set I : Submodule (ZMod 2) X := W ⊓ W' with hI
  have hxI : x ∈ I := ⟨hxW, hxW'⟩
  -- The offset is in its own affine coset, so its restriction lies in the agreed image.
  have hoffmem : S.offset W ∈ affineCoset (S.offset W) (S.dir W) := by
    rw [mem_affineCoset]; simp
  have hin : subRestrict I W inf_le_left (S.offset W) ∈
      subRestrict (W ⊓ W') W inf_le_left '' affineCoset (S.offset W) (S.dir W) :=
    ⟨S.offset W, hoffmem, rfl⟩
  rw [P.agree hadj] at hin
  -- Extract a representative `f'` on `W'` with the same restriction.
  obtain ⟨f', hf', hf'eq⟩ := hin
  -- Evaluate both sides at `⟨x, hxI⟩ : I`.
  have heval := LinearMap.congr_fun hf'eq (⟨x, hxI⟩ : I)
  rw [subRestrict_apply, subRestrict_apply] at heval
  -- `inclusion (⟨x, hxI⟩) = ⟨x, hxW⟩` on the left and `⟨x, hxW'⟩` on the right.
  have hinclW : (Submodule.inclusion (inf_le_left : I ≤ W) ⟨x, hxI⟩ : W) = ⟨x, hxW⟩ := rfl
  have hinclW' : (Submodule.inclusion (inf_le_right : I ≤ W') ⟨x, hxI⟩ : W') = ⟨x, hxW'⟩ := rfl
  rw [hinclW, hinclW'] at heval
  -- `f' ⟨x, hxW'⟩ = offset_{W'} ⟨x, hxW'⟩` since `x ∈ K_{W'}`.
  have hf'val : f' ⟨x, hxW'⟩ = S.offset W' ⟨x, hxW'⟩ :=
    eval_eq_offset_of_mem_localAnn S W' hf' hxW' hxKW'
  rw [hf'val] at heval
  exact heval.symm

/-- Offset agreement propagates along a walk through patches containing `x`: if `x ∈ K_W` at the
start, the offsets at `x` of the two endpoint patches agree. -/
theorem PatchAdjacency.offset_eq_of_walk (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (P : PatchAdjacency S family)
    {x : X} {W W' : Submodule (ZMod 2) X}
    (w : Grassmann.Affine.FiniteGraph.Walk (fun A B => P.adj A B ∧ x ∈ A ∧ x ∈ B) W W')
    (hxW : x ∈ W) (hxW' : x ∈ W')
    (hxKW : x ∈ sheafLocalAnn S W) :
    S.offset W ⟨x, hxW⟩ = S.offset W' ⟨x, hxW'⟩ := by
  induction w with
  | nil A =>
      have : (⟨x, hxW⟩ : A) = ⟨x, hxW'⟩ := by rfl
      rw [this]
  | @cons A B C hstep wBC ih =>
      obtain ⟨hadj, hxA, hxB⟩ := hstep
      -- membership carries to `B`.
      have hxKB : x ∈ sheafLocalAnn S B :=
        (P.line_mem_iff S hadj hxA hxB).mp hxKW
      -- offsets agree on the edge `A → B` at `x`.
      have hAB : S.offset A ⟨x, hxA⟩ = S.offset B ⟨x, hxB⟩ :=
        P.offset_eq_at S hadj hxA hxB hxKB
      -- and on the rest of the walk by induction.
      have hBC : S.offset B ⟨x, hxB⟩ = S.offset C ⟨x, hxW'⟩ := ih hxB hxW' hxKB
      have hAA : (⟨x, hxW⟩ : A) = ⟨x, hxA⟩ := rfl
      rw [hAA, hAB, hBC]

/-- **`OffsetIndependent` from connectivity.**  Under `PatchAdjacency`, any two family patches
containing `x` with `x` in both local annihilators have the same offset value at `x`. -/
theorem PatchAdjacency.offsetIndependent (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (P : PatchAdjacency S family) :
    OffsetIndependent S family := by
  intro x W hW hxW W' hW' hxW' hxKW _
  exact P.offset_eq_of_walk S (P.connected x W W' hW hW' hxW hxW') hxW hxW' hxKW

/-! ## Lemmas 5.2–5.4 assembled: global gluing data on a patch family -/

/--
**Global affine sheaf gluing data (Lemmas 5.2 and 5.3).**

Given `LineIndependent` and `OffsetIndependent` together with
`TwoPointPatch`, the global subspace `K = globalK …` and a chosen global offset
`f₀ = extend(globalOffsetMap …)` constitute `GlobalAffineSheafDataOn S family`.  Together with
`exists_global_affine_coset_on` this gives the exact global affine coset restricting to every
local coset on the family. -/
theorem exists_globalAffineSheafDataOn (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)}
    (hindep : LineIndependent S family) (htwo : TwoPointPatch family)
    (hoff : OffsetIndependent S family) :
    Nonempty (GlobalAffineSheafDataOn S family) := by
  classical
  -- Extend the global offset map `c : K → 𝔽` to `f₀ : X*`.
  obtain ⟨f₀, hf₀⟩ := LinearMap.exists_extend (globalOffsetMap S hindep htwo hoff)
  refine ⟨{
    K := globalK S family hindep htwo
    f₀ := f₀
    dir_eq := fun W hW => dualAnnihilator_comap_globalK_eq S hindep htwo hW
    offset_mem := ?_ }⟩
  intro W hW
  -- `dir W = ann(comap W.subtype K)`; show the difference annihilates that subspace.
  rw [← dualAnnihilator_comap_globalK_eq S hindep htwo hW, Submodule.mem_dualAnnihilator]
  intro z hz
  -- `z : W` with `(z : X) ∈ K`.
  rw [Submodule.mem_comap] at hz
  have hzX : (z : X) ∈ globalK S family hindep htwo := hz
  -- Evaluate `f₀ z = globalOffsetVal ⟨z, _⟩` via the extension equation.
  have hf₀z : f₀ (z : X) = globalOffsetVal S hindep htwo ⟨(z : X), hzX⟩ := by
    have := LinearMap.congr_fun hf₀ (⟨(z : X), hzX⟩ : globalK S family hindep htwo)
    simpa using this
  -- And `globalOffsetVal ⟨z, _⟩ = offset_W z` on the witness patch `W`.
  have hval : globalOffsetVal S hindep htwo ⟨(z : X), hzX⟩ = S.offset W ⟨(z : X), z.2⟩ :=
    globalOffsetVal_eq_on S hindep htwo hoff ⟨(z : X), hzX⟩ hW z.2
  have hzeq : (⟨(z : X), z.2⟩ : W) = z := Subtype.ext rfl
  simp only [LinearMap.sub_apply, globalRestrict_apply]
  rw [hf₀z, hval, hzeq, sub_self]

/--
**Main existence theorem (Lemmas 5.1–5.4).**

Given an affine sheaf `S`, the two-point-patch hypothesis, and patch-adjacency data `P` (exact
agreement on the intersection of adjacent patches, and connectivity of the patches containing a
fixed point), there exists family-restricted global gluing data `GlobalAffineSheafDataOn S family`.

Composing with `exists_global_affine_coset_on`, the global affine coset
`Γ = affineCoset f₀ K.dualAnnihilator` restricts on every family patch `W` exactly to the local
affine coset `F W = affineCoset (offset W) (dir W)`. -/
theorem exists_globalAffineSheafDataOn_of_patchAdjacency (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (htwo : TwoPointPatch family)
    (P : PatchAdjacency S family) :
    Nonempty (GlobalAffineSheafDataOn S family) :=
  exists_globalAffineSheafDataOn S (P.lineIndependent S) htwo (P.offsetIndependent S)

/-- **Main theorem, coset form.**  Under the hypotheses of
`exists_globalAffineSheafDataOn_of_patchAdjacency`, there are global gluing data `(K, f₀)` such
that `res_W (affineCoset f₀ K.dualAnnihilator) = affineCoset (offset W) (dir W)` for every
`W ∈ family`. -/
theorem exists_global_affine_coset_of_patchAdjacency (S : AffineSheaf (X := X))
    {family : Set (Submodule (ZMod 2) X)} (htwo : TwoPointPatch family)
    (P : PatchAdjacency S family) :
    ∃ G : GlobalAffineSheafDataOn S family, ∀ W ∈ family,
      globalRestrict W '' affineCoset G.f₀ G.K.dualAnnihilator =
        affineCoset (S.offset W) (S.dir W) := by
  obtain ⟨G⟩ := exists_globalAffineSheafDataOn_of_patchAdjacency S htwo P
  exact ⟨G, exists_global_affine_coset_on S G⟩

end

end AffineSheafGluing

end
end UniqueGames
