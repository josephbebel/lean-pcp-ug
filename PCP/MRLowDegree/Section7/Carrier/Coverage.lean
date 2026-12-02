import PCP.MRLowDegree.Section7.Carrier.FrameRealization
import PCP.LinearAlgebra.AffineFunctionalCounting
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Lemma 7.3 of Moshkovitz–Raz: covering a clique hyperplane by family slices

This file proves the `fraction_covered` field of `CliqueFrame` in the proof of Lemma 7.3 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*: for every clique
hyperplane `s ∈ U`, more than a `2d/|𝔽|` fraction of the points of `s` lie on the union of the
two selected families of `2d+1` hyperplanes. (The point set of a represented hyperplane is its
`carrier`.)

## The paper's argument (proof of Lemma 7.3)

> Let `s ∈ U`.  Necessarily, `s` intersects the `s_j`'s or the `s'_j`'s (or
> both).  Hence `Q|s` and `A(s)` identify on more than `2d/|𝔽|` of the points
> on `s`.

The first family `s_0, …, s_{2d}` consists of `2d+1` parallel hyperplanes at distinct offsets
`c_0, …, c_{2d}` along the `y_k` axis. If `s` is transverse to their common direction, the slices
`s ∩ s_i` are level sets of the `y_k`-coordinate on `s` and together cover a `(2d+1)/|𝔽|`
fraction of `s`, and `2d+1 > 2d`. If `s` is not transverse to the first family, it is transverse
to the second (the `y_1` direction).

## The count

On a hyperplane `s` transverse to the family direction, the transverse coordinate of `s.point x`
is an affine functional `φ(x) = ℓ x + b` of `x ∈ F^k` with surjective linear part, and
`s.point x` lies on the `i`th family member exactly when `φ(x) = c_i`. So the covered set
contains `{x : φ(x) ∈ {c_0, …, c_{2d}}}`, which has probability `(2d+1)/|𝔽|`
(`PCP.FiniteLinearAlgebra.eventProb_affine_mem_finset`).

## Main results

* `eventProb_meet_family_gt_of_affineSlicing`: the bound `> 2d/|𝔽|` from an affine slicing of
  one family, given a surjective linear part `ℓ`, a shift `b`, injective offsets `c`, and the
  implication `ℓ x + b = c j → s.point x ∈ carrier(fam j)`.
* `fraction_covered_of_transverse_data`: the `fraction_covered` field from the presentation of
  each family's hyperplanes as cosets of its direction, together with transverse coordinates.
-/

namespace PCP.MRLowDegree
section

open DHK
open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ]
variable {k : ℕ}

omit [Field K] [Algebra K F] [Field F] [Fintype K] [Fintype F] [Fintype Fˣ] [Fintype Kˣ] in
/-- For an injective `c : Fin (2d+1) → F`, the image of `c` has `2d+1 > 2d` elements: the
`2d+1` hyperplanes `s_0, …, s_{2d}` of Lemma 7.3 sit at distinct offsets. -/
theorem image_card_gt_two_mul_of_injective {d : ℕ}
    (c : Fin (2 * d + 1) → F) (hc : Function.Injective c) :
    2 * d < (Finset.univ.image c).card := by
  rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  omega

/-! ## Transverse coordinates and coset membership

A codimension-1 `F`-submodule `W` of `F^m`, a vector `A ∉ W` and an anchor `c₀` give every point
`y` a unique transverse coordinate `t` with `c₀ + t • A - y ∈ W`
(`exists_unique_transverse_coord`). Two points lie in the same coset of `W` iff their transverse
coordinates agree, so membership of `y` in the coset `z + W` is the condition
`transverseCoord y = transverseCoord z`. This is why the points of `s` on a family member form a
level set of the transverse coordinate. -/

omit [Field K] [Algebra K F] [Fintype K] [Fintype F] [Fintype Fˣ] [Fintype Kˣ] in
/-- **Transverse coordinates agree iff the points share a `W`-coset.**
For `A ∉ W` (`W` codim-1) with transverse coordinates `t` of `y` and `t'` of `z`
(`c₀ + t • A - y ∈ W`, `c₀ + t' • A - z ∈ W`), we have `t = t' ↔ y - z ∈ W`. -/
theorem transverseCoord_eq_iff_sub_mem
    {m : ℕ} (W : Submodule F (Fin m → F))
    (A c₀ y z : Fin m → F) (hA : A ∉ W) (t t' : F)
    (ht : c₀ + t • A - y ∈ W) (ht' : c₀ + t' • A - z ∈ W) :
    t = t' ↔ y - z ∈ W := by
  constructor
  · intro htt
    subst htt
    have hsub : (c₀ + t • A - y) - (c₀ + t • A - z) ∈ W := W.sub_mem ht ht'
    have heq : (c₀ + t • A - y) - (c₀ + t • A - z) = z - y := by abel
    rw [heq] at hsub
    have : -(z - y) ∈ W := W.neg_mem hsub
    simpa [neg_sub] using this
  · intro hyz
    -- `(t - t') • A ∈ W` (combine the two memberships and `y - z ∈ W`); `A ∉ W` ⇒ `t = t'`.
    have hAmem : (t - t') • A ∈ W := by
      have h1 : (c₀ + t • A - y) - (c₀ + t' • A - z) ∈ W := W.sub_mem ht ht'
      have h2 : ((c₀ + t • A - y) - (c₀ + t' • A - z)) + (y - z) ∈ W := W.add_mem h1 hyz
      have heq : ((c₀ + t • A - y) - (c₀ + t' • A - z)) + (y - z) = (t - t') • A := by
        rw [sub_smul]; abel
      rwa [heq] at h2
    by_contra hne
    have hunit : (t - t') ≠ 0 := sub_ne_zero.mpr hne
    have : A ∈ W := by
      have := W.smul_mem (t - t')⁻¹ hAmem
      rwa [smul_smul, inv_mul_cancel₀ hunit, one_smul] at this
    exact hA this

omit [Field K] [Algebra K F] [Fintype K] [Fintype F] [Fintype Fˣ] [Fintype Kˣ] in
/-- Coset membership as a level set of the transverse coordinate. A point `y` lies in the
coset `z + W` iff its transverse coordinate `t` (`c₀ + t • A - y ∈ W`) equals the transverse
coordinate `t'` of `z` (`c₀ + t' • A - z ∈ W`). -/
theorem mem_coset_iff_transverseCoord_eq
    {m : ℕ} (W : Submodule F (Fin m → F))
    (A c₀ y z : Fin m → F) (hA : A ∉ W) (t t' : F)
    (ht : c₀ + t • A - y ∈ W) (ht' : c₀ + t' • A - z ∈ W) :
    y ∈ (fun w => z + w) '' (W : Set (Fin m → F)) ↔ t = t' := by
  rw [transverseCoord_eq_iff_sub_mem (F := F) W A c₀ y z hA t t' ht ht']
  constructor
  · rintro ⟨w, hw, rfl⟩
    have : z + w - z = w := by abel
    rw [this]; exact hw
  · intro hyz
    exact ⟨y - z, hyz, by show z + (y - z) = y; rw [add_sub_cancel]⟩

/-! ## The affine functional `φ_d`

The transverse coordinate of `s.point x` is an affine map `φ_d(x) = ℓ x + b`. Take a linear
functional `φ : F^m →ₗ F` with `φ A = 1` and `ker φ = W` (`= d.dir`); then
`ℓ := φ ∘ directionVectorₗ s` (surjective when `s` is transverse to `W`, i.e.
`s.directionFSubmodule ⊄ W`) and `b := φ(s.base − c₀)` satisfy
`c₀ + (ℓ x + b) • A − s.point x ∈ W`, so by uniqueness (`exists_unique_transverse_coord`)
`ℓ x + b` is the transverse coordinate of `s.point x`. -/

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A codimension-1 `F`-submodule of `F^m` is a coatom of the submodule lattice:
the quotient is a simple module (finrank 1), so the quotient map's kernel — the
submodule itself — is a coatom. -/
theorem isCoatom_of_finrank_quotient_eq_one
    {m : ℕ} (W : Submodule F (Fin m → F))
    (hcodim : Module.finrank F ((Fin m → F) ⧸ W) = 1) : IsCoatom W := by
  have hsimple : IsSimpleModule F ((Fin m → F) ⧸ W) := by
    rw [isSimpleModule_iff_finrank_eq_one]; exact hcodim
  have hco := LinearMap.isCoatom_ker_of_surjective (f := W.mkQ) W.mkQ_surjective
  rwa [Submodule.ker_mkQ] at hco

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Two codimension-1 submodules with `P ≤ Q` are equal: otherwise `P < Q` and `P` a coatom
would force `Q = ⊤`. In Lemma 7.3 this says a clique hyperplane parallel to a family direction
has that direction. -/
theorem eq_of_le_of_finrank_quotient_eq_one
    {m : ℕ} (P Q : Submodule F (Fin m → F))
    (hP : Module.finrank F ((Fin m → F) ⧸ P) = 1)
    (hQ : Module.finrank F ((Fin m → F) ⧸ Q) = 1)
    (hle : P ≤ Q) : P = Q := by
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exact absurd ((isCoatom_of_finrank_quotient_eq_one P hP).2 Q h)
      (isCoatom_of_finrank_quotient_eq_one Q hQ).1

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Transversality dichotomy (Lemma 7.3: `s` intersects the `s_j`'s or the `s'_j`'s). A
codimension-1 direction `S` cannot be contained in both of two distinct codimension-1
directions `P ≠ Q`, since that would force `S = P` and `S = Q`. So `S` is transverse to at least
one family. -/
theorem not_le_or_not_le_of_finrank_quotient_eq_one
    {m : ℕ} (S P Q : Submodule F (Fin m → F))
    (hP : Module.finrank F ((Fin m → F) ⧸ P) = 1)
    (hQ : Module.finrank F ((Fin m → F) ⧸ Q) = 1)
    (hS : Module.finrank F ((Fin m → F) ⧸ S) = 1)
    (hPQ : P ≠ Q) : ¬ S ≤ P ∨ ¬ S ≤ Q := by
  by_contra h
  push Not at h
  exact hPQ ((eq_of_le_of_finrank_quotient_eq_one S P hS hP h.1).symm.trans
    (eq_of_le_of_finrank_quotient_eq_one S Q hS hQ h.2))

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- For a codimension-1 `F`-submodule `W` of `F^m` and a vector `A ∉ W`, there is a linear
functional `φ` with `φ A = 1` and `ker φ = W`: the projection onto `span{A}` along `W` (a coatom,
since `F^m ⧸ W` has dimension 1), composed with the isomorphism `span{A} ≅ F`. -/
theorem exists_codim_one_functional
    {m : ℕ} (W : Submodule F (Fin m → F))
    (hcodim : Module.finrank F ((Fin m → F) ⧸ W) = 1)
    (A : Fin m → F) (hA : A ∉ W) :
    ∃ φ : (Fin m → F) →ₗ[F] F, φ A = 1 ∧ LinearMap.ker φ = W := by
  classical
  have hA_ne : A ≠ 0 := fun h => hA (h ▸ W.zero_mem)
  have hcoatom : IsCoatom W := isCoatom_of_finrank_quotient_eq_one W hcodim
  have hcompl : IsCompl W (Submodule.span F {A}) :=
    Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hcoatom hA
  set proj := Submodule.projectionOnto (Submodule.span F {A}) W hcompl.symm with hproj
  set iso := (LinearEquiv.toSpanNonzeroSingleton F (Fin m → F) A hA_ne).symm with hiso
  have hAmem : A ∈ Submodule.span F {A} := Submodule.mem_span_singleton_self A
  refine ⟨iso.toLinearMap ∘ₗ proj, ?_, ?_⟩
  · have hprojA : proj A = ⟨A, hAmem⟩ :=
      Submodule.projectionOnto_apply_left hcompl.symm ⟨A, hAmem⟩
    show iso (proj A) = 1
    rw [hprojA, hiso, LinearEquiv.symm_apply_eq]; apply Subtype.ext
    simp [LinearEquiv.toSpanNonzeroSingleton_apply]
  · rw [LinearMap.ker_comp_of_ker_eq_bot _
        (by rw [LinearMap.ker_eq_bot]; exact iso.injective),
      hproj, Submodule.ker_projectionOnto]

/-- The direction-vector map of a represented flat, packaged as an `F`-linear map
`(Fin k → F) →ₗ[F] (Fin m → F)`.  Its underlying function is `directionVector`. -/
def SubfieldAffineFlat.directionVectorₗ {k m : ℕ} (s : SubfieldAffineFlat K F k m) :
    (Fin k → F) →ₗ[F] (Fin m → F) :=
  ∑ i : Fin k, LinearMap.smulRight (LinearMap.proj i)
    (embeddedSubfieldVector (K := K) (F := F) (s.direction i))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
@[simp]
theorem SubfieldAffineFlat.directionVectorₗ_apply {k m : ℕ}
    (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    s.directionVectorₗ a = s.directionVector a := by
  rw [directionVectorₗ, LinearMap.sum_apply, SubfieldAffineFlat.directionVector_eq_sum]
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- The affine transverse-coordinate functional of a flat. For a flat `s` transverse to the
codimension-1 direction `W` (`s.directionFSubmodule ⊄ W`), there are a surjective linear map
`ℓ` and a shift `b` such that `ℓ x + b` is the transverse coordinate of `s.point x` against
`(A, c₀)`, i.e. `c₀ + (ℓ x + b) • A − s.point x ∈ W`. -/
theorem exists_affineSlicing_of_flat_transverse
    {k m : ℕ} (s : SubfieldAffineFlat K F k m)
    (W : Submodule F (Fin m → F))
    (hcodim : Module.finrank F ((Fin m → F) ⧸ W) = 1)
    (A c₀ : Fin m → F) (hA : A ∉ W)
    (htrans : ¬ s.directionFSubmodule ≤ W) :
    ∃ (ℓ : (Fin k → F) →ₗ[F] F) (b : F),
      Function.Surjective ℓ ∧
      ∀ x : Fin k → F, c₀ + (ℓ x + b) • A - s.point x ∈ W := by
  classical
  obtain ⟨φ, hφA, hφker⟩ := exists_codim_one_functional W hcodim A hA
  refine ⟨φ ∘ₗ s.directionVectorₗ, φ (s.base - c₀), ?_, ?_⟩
  · -- `ℓ` surjective ⟺ `ℓ ≠ 0` ⟺ `s` transverse to `W`
    apply LinearMap.surjective
    intro hzero
    apply htrans
    rw [SubfieldAffineFlat.directionFSubmodule, Submodule.span_le]
    rintro v ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← hφker, LinearMap.mem_ker]
    have hcomp : (φ ∘ₗ s.directionVectorₗ) (Pi.single i 1) = 0 := by rw [hzero]; rfl
    rw [LinearMap.comp_apply, s.directionVectorₗ_apply] at hcomp
    have hsingle : s.directionVector (Pi.single i (1 : F)) =
        embeddedSubfieldVector (K := K) (F := F) (s.direction i) := by
      rw [SubfieldAffineFlat.directionVector_eq_sum]
      simp [Pi.single_apply]
    rwa [hsingle] at hcomp
  · -- the membership: `φ` annihilates `c₀ + (ℓx+b)•A − s.point x`, so it lies in `ker φ = W`
    intro x
    rw [← hφker, LinearMap.mem_ker]
    have hℓ : (φ ∘ₗ s.directionVectorₗ) x = φ (s.directionVector x) := by
      rw [LinearMap.comp_apply, s.directionVectorₗ_apply]
    have hpt : φ (s.point x) = φ s.base + φ (s.directionVector x) := by
      rw [show s.point x = s.base + s.directionVector x from rfl, map_add]
    rw [map_sub, map_add, map_smul, hℓ, hpt, map_sub, hφA]
    ring

omit [Fintype Fˣ] [Fintype Kˣ] in
/--
Family-slice coverage (Lemma 7.3, the count). Suppose there are a surjective linear map
`ℓ : (Fin k → F) →ₗ[F] F`, a shift `b` and injective offsets `c : Fin (2d+1) → F` such that

  `ℓ x + b = c j → sPoint x ∈ carrier(fam j)`,

and let `meet` be an event implied by `sPoint x ∈ carrier(fam j)` for every `j`. Then
`meet` has probability greater than `2d/|𝔽|`: it contains `{x : ℓ x + b ∈ image c}`, which has
probability `(2d+1)/|𝔽|` (`eventProb_affine_mem_finset`). -/
theorem eventProb_meet_family_gt_of_affineSlicing
    [Nonempty (Fin k → F)]
    {d : ℕ}
    (meet : (Fin k → F) → Prop)
    (fam : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k)
    (sPoint : (Fin k → F) → ManifoldAmbient F (k + 1))
    (hmeet :
      ∀ x : Fin k → F, ∀ j : Fin (2 * d + 1),
        sPoint x ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (fam j)).carrier →
          meet x)
    (ℓ : (Fin k → F) →ₗ[F] F) (hℓ : Function.Surjective ℓ) (b : F)
    (c : Fin (2 * d + 1) → F) (hc : Function.Injective c)
    (hslice :
      ∀ x : Fin k → F, ∀ j : Fin (2 * d + 1),
        ℓ x + b = c j →
          sPoint x ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (fam j)).carrier) :
    ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) < eventProb meet := by
  classical
  -- The event `{x : ℓ x + b ∈ image c}` sits inside the meeting event.
  have hcontain :
      ∀ x : Fin k → F,
        (ℓ x + b ∈ Finset.univ.image c) → meet x := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, _, hj⟩ := hx
    exact hmeet x j (hslice x j hj.symm)
  -- Its probability is `(2d+1)/|F| > 2d/|F|`.
  have hcount :
      eventProb (fun x : Fin k → F => ℓ x + b ∈ Finset.univ.image c) =
        ((Finset.univ.image c).card : ℝ) / (Fintype.card F : ℝ) :=
    PCP.FiniteLinearAlgebra.eventProb_affine_mem_finset
      (V := Fin k → F) ℓ hℓ b (Finset.univ.image c)
  have hcard_gt : 2 * d < (Finset.univ.image c).card :=
    image_card_gt_two_mul_of_injective (d := d) c hc
  have hcardF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hnum : ((2 * d : ℕ) : ℝ) < ((Finset.univ.image c).card : ℝ) := by
    exact_mod_cast hcard_gt
  have hlt :
      ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) <
        ((Finset.univ.image c).card : ℝ) / (Fintype.card F : ℝ) :=
    div_lt_div_of_pos_right hnum hcardF_pos
  calc
    ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ)
        < ((Finset.univ.image c).card : ℝ) / (Fintype.card F : ℝ) := hlt
    _ = eventProb (fun x : Fin k → F => ℓ x + b ∈ Finset.univ.image c) := hcount.symm
    _ ≤ eventProb meet := eventProb_mono hcontain

/-! ## The `CliqueFrame.fraction_covered` field

The meeting event of `fraction_covered` is the disjunction over both families,

  `M(x) := ∃ j, s.point x ∈ carrier(firstNode j) ∨ s.point x ∈ carrier(secondNode j)`.

By the transversality dichotomy, `s` is transverse to the direction of the first family or of the
second; the affine slicing of that family applies, and the meeting event contains its slices.
The hypothesis `hfamily` is the disjunction of the two slicing conditions. -/

omit [Fintype Fˣ] [Fintype Kˣ] in
/--
`fraction_covered` from an affine slicing (Lemma 7.3). For a clique member `s`, given a surjective
linear map `ℓ`, a shift `b` and injective offsets `c` such that the slicing condition
`ℓ x + b = c j → s.point x ∈ carrier(fam j)` holds for the first or for the second family
(`hfamily`), the probability that `s.point x` lies on a member of either family exceeds
`2d/|𝔽|`.
-/
theorem fraction_covered_of_affineSlicing
    [Nonempty (Fin k → F)]
    {d : ℕ}
    (s : PlowDimRepresentedHyperplaneIndex K F k)
    (firstNode secondNode : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k)
    (ℓ : (Fin k → F) →ₗ[F] F) (hℓ : Function.Surjective ℓ) (b : F)
    (c : Fin (2 * d + 1) → F) (hc : Function.Injective c)
    -- the family `s` is transverse to (left = first, right = second), with the
    -- transverse-coordinate ↔ coset-membership identification at the distinct `c j`
    (hfamily :
      (∀ x : Fin k → F, ∀ j : Fin (2 * d + 1),
        ℓ x + b = c j →
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier) ∨
      (∀ x : Fin k → F, ∀ j : Fin (2 * d + 1),
        ℓ x + b = c j →
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier)) :
    ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) <
      eventProb (fun x : ManifoldAmbient F k =>
        ∃ j : Fin (2 * d + 1),
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier ∨
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier) := by
  classical
  rcases hfamily with hfirst | hsecond
  · -- `s` transverse to the first family
    exact eventProb_meet_family_gt_of_affineSlicing (K := K) (F := F) (k := k) (d := d)
      _ firstNode
      (fun x => (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x)
      (fun x j hx => ⟨j, Or.inl hx⟩) ℓ hℓ b c hc hfirst
  · -- `s` transverse to the second family
    exact eventProb_meet_family_gt_of_affineSlicing (K := K) (F := F) (k := k) (d := d)
      _ secondNode
      (fun x => (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x)
      (fun x j hx => ⟨j, Or.inr hx⟩) ℓ hℓ b c hc hsecond

omit [Fintype Fˣ] [Fintype Kˣ] in
/--
Slice membership for one family (Lemma 7.3). Let `s` be transverse to a codimension-1 direction
`W` (`htrans`), let the family members be cosets `carrier(node j) = z j + W` (`hcarr`), and let
`c j` be the transverse coordinate of `z j` (`hz`). Then there are a surjective linear map `ℓ`
and a shift `b` with `ℓ x + b = c j → s.point x ∈ carrier(node j)`. The functional comes from
`exists_affineSlicing_of_flat_transverse`, and the membership from
`mem_coset_iff_transverseCoord_eq`. -/
theorem family_slice_membership
    {d : ℕ}
    (s : PlowDimRepresentedHyperplaneIndex K F k)
    (node : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k)
    (W : Submodule F (ManifoldAmbient F (k + 1)))
    (hcodimW : Module.finrank F (ManifoldAmbient F (k + 1) ⧸ W) = 1)
    (A c₀ : ManifoldAmbient F (k + 1)) (hA : A ∉ W)
    (htrans :
      ¬ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).directionFSubmodule ≤ W)
    (c : Fin (2 * d + 1) → F)
    (z : Fin (2 * d + 1) → ManifoldAmbient F (k + 1))
    (hcarr : ∀ j,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (node j)).carrier =
        (fun w => z j + w) '' (W : Set (ManifoldAmbient F (k + 1))))
    (hz : ∀ j, c₀ + (c j) • A - z j ∈ W) :
    ∃ (ℓ : (Fin k → F) →ₗ[F] F) (b : F),
      Function.Surjective ℓ ∧
      ∀ x : Fin k → F, ∀ j : Fin (2 * d + 1),
        ℓ x + b = c j →
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (node j)).carrier := by
  obtain ⟨ℓ, b, hsurj, ht⟩ :=
    exists_affineSlicing_of_flat_transverse
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s) W hcodimW A c₀ hA htrans
  refine ⟨ℓ, b, hsurj, ?_⟩
  intro x j hxj
  rw [hcarr j]
  exact (mem_coset_iff_transverseCoord_eq (F := F) W A c₀
    ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x) (z j) hA
    (ℓ x + b) (c j) (ht x) (hz j)).mpr hxj

omit [Fintype Fˣ] [Fintype Kˣ] in
/--
`fraction_covered` from per-family transverse data (Lemma 7.3). Let the two families have
distinct codimension-1 directions `dir dFirst ≠ dir dSecond`, with transverse vectors `A ∉ dir`,
anchors `c₀`, injective offsets `c`, the members presented as cosets `carrier(node j) = z j + dir`,
and `c j` the transverse coordinate of `z j`. Then for every clique hyperplane `s` the
probability that `s.point x` lies on a member of either family exceeds `2d/|𝔽|`.

The dichotomy `not_le_or_not_le_of_finrank_quotient_eq_one` picks a family to which `s` is
transverse, `family_slice_membership` gives its slicing, and `fraction_covered_of_affineSlicing`
does the count. -/
theorem fraction_covered_of_transverse_data
    [Nonempty (Fin k → F)]
    {d : ℕ}
    (s : PlowDimRepresentedHyperplaneIndex K F k)
    (firstNode secondNode : Fin (2 * d + 1) → PlowDimRepresentedHyperplaneIndex K F k)
    (dFirst dSecond : RepresentedHyperplaneDirection K F k)
    (hdir_ne :
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dFirst ≠
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dSecond)
    (AFirst c₀First : ManifoldAmbient F (k + 1))
    (hAFirst : AFirst ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dFirst)
    (cFirst : Fin (2 * d + 1) → F) (hcFirst : Function.Injective cFirst)
    (zFirst : Fin (2 * d + 1) → ManifoldAmbient F (k + 1))
    (hcarrFirst : ∀ j,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier =
        (fun w => zFirst j + w) ''
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dFirst :
            Set (ManifoldAmbient F (k + 1))))
    (hzFirst : ∀ j,
      c₀First + (cFirst j) • AFirst - zFirst j ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dFirst)
    (ASecond c₀Second : ManifoldAmbient F (k + 1))
    (hASecond : ASecond ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dSecond)
    (cSecond : Fin (2 * d + 1) → F) (hcSecond : Function.Injective cSecond)
    (zSecond : Fin (2 * d + 1) → ManifoldAmbient F (k + 1))
    (hcarrSecond : ∀ j,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier =
        (fun w => zSecond j + w) ''
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dSecond :
            Set (ManifoldAmbient F (k + 1))))
    (hzSecond : ∀ j,
      c₀Second + (cSecond j) • ASecond - zSecond j ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dSecond) :
    ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) <
      eventProb (fun x : ManifoldAmbient F k =>
        ∃ j : Fin (2 * d + 1),
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (firstNode j)).carrier ∨
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x ∈
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (secondNode j)).carrier) := by
  classical
  -- `s`'s direction is codim-1; the dichotomy picks the family `s` is transverse to.
  have hScodim :
      Module.finrank F (ManifoldAmbient F (k + 1) ⧸
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).directionFSubmodule) = 1 :=
    RepresentedHyperplaneDirection.dir_codim_one_ofIndex (K := K) (F := F) (k := k) s
  rcases not_le_or_not_le_of_finrank_quotient_eq_one
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).directionFSubmodule
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dFirst)
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dSecond)
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) dFirst)
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) dSecond)
      hScodim hdir_ne with htF | htS
  · obtain ⟨ℓ, b, hsurj, himpl⟩ :=
      family_slice_membership (K := K) (F := F) (k := k) s firstNode
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dFirst)
        (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) dFirst)
        AFirst c₀First hAFirst htF cFirst zFirst hcarrFirst hzFirst
    exact fraction_covered_of_affineSlicing (K := K) (F := F) (k := k) s firstNode secondNode
      ℓ hsurj b cFirst hcFirst (Or.inl himpl)
  · obtain ⟨ℓ, b, hsurj, himpl⟩ :=
      family_slice_membership (K := K) (F := F) (k := k) s secondNode
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dSecond)
        (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) dSecond)
        ASecond c₀Second hASecond htS cSecond zSecond hcarrSecond hzSecond
    exact fraction_covered_of_affineSlicing (K := K) (F := F) (k := k) s firstNode secondNode
      ℓ hsurj b cSecond hcSecond (Or.inr himpl)

/-! ## Where the slicing data comes from

`fraction_covered_of_affineSlicing` reduces `CliqueFrame.fraction_covered` to the data
`ℓ`, `b`, `c`, `hfamily`, which come from the geometry as follows.

* The functional `ℓ` and shift `b`. Fix the family direction `d` (codimension 1,
  `RepresentedHyperplaneDirection.dir_codim_one`), a transverse vector `A ∉ d.dir` and an anchor
  `c₀` (from the aligned frame, `exists_alignedKRationalFrame`). The transverse coordinate of
  `s.point x`, the unique `t` with `c₀ + t • A - s.point x ∈ d.dir`
  (`exists_unique_transverse_coord`), is an affine function `φ_d(x) = ℓ x + b` of `x`, because
  `s.point x = s.base + s.directionVector x` is affine in `x` and the transverse coordinate is
  linear on the quotient `F^{k+1} ⧸ d.dir ≅ F`. Its linear part `ℓ` is surjective when `s` is
  transverse to `d`. The construction is `exists_codim_one_functional`,
  `SubfieldAffineFlat.directionVectorₗ` and `exists_affineSlicing_of_flat_transverse`.

* The offsets `c j := carrierTransverseCoord d A c₀ hA (fiber j)`
  (`PCP.MRLowDegree.Section7.Frame.ChartAlignment`): the transverse coordinate of the anchor of the
  `j`th family member, injective over distinct members by `carrierTransverseCoord_injOn`.

* `hfamily`. The equivalence `s.point x ∈ carrier(fam j) ↔ φ_d(x) = c j` is
  `mem_coset_iff_transverseCoord_eq`. The transversality dichotomy
  (`not_le_or_not_le_of_finrank_quotient_eq_one`, from `eq_of_le_of_finrank_quotient_eq_one`; in
  the paper, `s` meets the `s_j` or the `s'_j`) gives the disjunction: `s` cannot be parallel to
  both the `y_k` direction (first family) and the `y_1` direction (second family).

`fraction_covered_of_transverse_data` proves the whole field from this per-family data. It is
applied in `Lemma73Carrier.exists_cliqueFrame`, which reads the data off the selected families
(`exists_alignedKRationalFrame`, `SelectedRichTransverseFamilies`,
`carrier_representative_eq_base_add_dir`). -/

end

end
end PCP.MRLowDegree
