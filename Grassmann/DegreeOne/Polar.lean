import Grassmann.DegreeOne.GrassmannGraph
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Isotropic flats in binary orthogonal polar spaces

Restriction to maximal flats, exchange and connectivity of maximal flats, and the local incidence lemmas for degree-one functions.
-/

namespace Grassmann.DegreeOne

namespace Polar

open Grassmann.Affine

noncomputable section

open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A submodule is *totally isotropic* w.r.t. a quadratic form `Q` if `Q` vanishes on it. -/
def IsIsotropicSubmodule (Q : QuadraticForm (ZMod 2) V) (S : Submodule (ZMod 2) V) : Prop :=
  ∀ v ∈ S, Q v = 0

/-- The plus-type condition used by the paper for `O⁺(2n,2)`.  Over `𝔽₂`, the existence of an
`n`-dimensional totally isotropic subspace is the Witt-index formulation of plus type; the
separate nondegeneracy conjunct rules out degenerate quadratic forms. -/
def IsPlusType (Q : QuadraticForm (ZMod 2) V) (n : ℕ) : Prop :=
  Q.Nondegenerate ∧
    ∃ A : LinFlat (ZMod 2) V n, IsIsotropicSubmodule Q A.carrier

/-- Total isotropy is inherited by submodules. -/
theorem isIsotropicSubmodule_mono {Q : QuadraticForm (ZMod 2) V}
    {S T : Submodule (ZMod 2) V} (hT : IsIsotropicSubmodule Q T) (hST : S ≤ T) :
    IsIsotropicSubmodule Q S := by
  intro v hv
  exact hT v (hST hv)

/-- **Totally isotropic `k`-spaces of `Q`**: the vertex set of the polar-space graph on
`k`-spaces. The paper's `O⁺(2n,2)` hypothesis is recorded separately by `IsPlusType`. -/
def IsotropicSpace (Q : QuadraticForm (ZMod 2) V) (k : ℕ) : Type _ :=
  {S : LinFlat (ZMod 2) V k // IsIsotropicSubmodule Q S.carrier}

instance instFintypeIsotropicSpace [Fintype V] {Q : QuadraticForm (ZMod 2) V} {k : ℕ} :
    Fintype (IsotropicSpace Q k) := by
  unfold IsotropicSpace IsIsotropicSubmodule; infer_instance

/-- The inclusion of totally isotropic `k`-spaces into all `k`-spaces of the ambient Grassmann
graph. -/
def toLinFlat {Q : QuadraticForm (ZMod 2) V} {k : ℕ} (S : IsotropicSpace Q k) :
    LinFlat (ZMod 2) V k :=
  S.val

/-! ### Restriction to a maximal totally isotropic flat

The paper first restricts to a maximal `A` and then applies the ordinary Grassmann
classification inside `A`. The restriction maps a subspace of `A` to an ambient subspace;
total isotropy follows from `isIsotropicSubmodule_mono`. -/

/-- View a `k`-subspace of a totally isotropic flat `A` as an isotropic ambient `k`-space. -/
def maximalFlatRestriction {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier)
    (L : LinFlat (ZMod 2) A.carrier k) : IsotropicSpace Q k := by
  let e := LinFlat.belowEquivSubspace A (t := k)
  exact ⟨(e.symm L).1, isIsotropicSubmodule_mono hA (e.symm L).2⟩

/-- Restrict a function on isotropic `k`-spaces to the `k`-spaces inside `A`. -/
def restrictToMaximal {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier)
    (f : IsotropicSpace Q k → ℝ) : LinFlat (ZMod 2) A.carrier k → ℝ :=
  fun L => f (maximalFlatRestriction A hA L)

/-- The identification `belowEquivSubspace` of subflats of `A` with ambient subflats below `A`
preserves point/flat incidence.  This is the coordinate change used in the affine expansion of
the restriction step. -/
lemma belowPointIndicator {n k : ℕ} {A : LinFlat (ZMod 2) V n}
    (L : LinFlat (ZMod 2) A.carrier k) (p : LinFlat (ZMod 2) A.carrier 1) :
    Grassmann.DegreeOne.GrassmannGraph.pointIndicator
        ((LinFlat.belowEquivSubspace A (t := 1)).symm p).1
        ((LinFlat.belowEquivSubspace A (t := k)).symm L).1 =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator p L := by
  classical
  have hle :
      (((LinFlat.belowEquivSubspace A (t := 1)).symm p).1.carrier ≤
        ((LinFlat.belowEquivSubspace A (t := k)).symm L).1.carrier) ↔
      p.carrier ≤ L.carrier := by
    change p.carrier.map A.carrier.subtype ≤ L.carrier.map A.carrier.subtype ↔
      p.carrier ≤ L.carrier
    constructor
    · intro h
      have h' : p.carrier ≤ Submodule.comap A.carrier.subtype
          (L.carrier.map A.carrier.subtype) :=
        (Submodule.map_le_iff_le_comap).mp h
      rw [Submodule.comap_map_eq_of_injective (Submodule.subtype_injective A.carrier)] at h'
      exact h'
    · intro h
      exact Submodule.map_mono h
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator]
  rw [hle]

/-- The companion of `belowPointIndicator` for hyperplane indicators: inclusion in a
hyperplane of `A` corresponds, after `belowEquivSubspace`, to ambient inclusion in the image
hyperplane. -/
lemma belowHyperplaneIndicator {n k : ℕ} {A : LinFlat (ZMod 2) V n}
    (π : LinFlat (ZMod 2) A.carrier (n - 1))
    (R : LinFlat (ZMod 2) V k) (hRA : R.carrier ≤ A.carrier) :
    Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π
        ((LinFlat.belowEquivSubspace A (t := k))
          (show A.Below k from ⟨R, hRA⟩)) =
      Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator
        ((LinFlat.belowEquivSubspace A (t := n - 1)).symm π).1 R := by
  classical
  let eₖ := LinFlat.belowEquivSubspace A (t := k)
  let eπ := LinFlat.belowEquivSubspace A (t := n - 1)
  let LR : A.Below k := ⟨R, hRA⟩
  have hiff :
      (eₖ LR).carrier ≤ π.carrier ↔
        R.carrier ≤ (eπ.symm π).1.carrier := by
    change R.carrier.comap A.carrier.subtype ≤ π.carrier ↔
      R.carrier ≤ π.carrier.map A.carrier.subtype
    constructor
    · intro h x hx
      let y : A.carrier := ⟨x, hRA hx⟩
      have hy : y ∈ R.carrier.comap A.carrier.subtype := hx
      have hyπ : y ∈ π.carrier := h hy
      exact ⟨y, hyπ, rfl⟩
    · intro h y hy
      have hyR : (y : V) ∈ R.carrier := hy
      have hyMap : (y : V) ∈ π.carrier.map A.carrier.subtype := h hyR
      rcases hyMap with ⟨z, hz, hzy⟩
      have hzy' : z = y := Subtype.ext hzy
      simpa [hzy'] using hz
  simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator]
  rw [hiff]

/-- The indicator of `p⁺ ∨ π⁺` transports along `belowEquivSubspace` by the two preceding
incidence laws.  Stating it as one evaluation lemma lets the overlap arguments compare values of
`p⁺ ∨ π⁺` directly, without a Fourier expansion. -/
lemma belowPointOrHyperplaneIndicator {n k : ℕ} {A : LinFlat (ZMod 2) V n}
    (q : LinFlat (ZMod 2) A.carrier 1)
    (τ : LinFlat (ZMod 2) A.carrier (n - 1))
    (R : LinFlat (ZMod 2) V k) (hRA : R.carrier ≤ A.carrier) :
    Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ
        ((LinFlat.belowEquivSubspace A (t := k))
          (show A.Below k from ⟨R, hRA⟩)) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
        ((LinFlat.belowEquivSubspace A (t := 1)).symm q).1
        ((LinFlat.belowEquivSubspace A (t := n - 1)).symm τ).1 R := by
  let e₁ := LinFlat.belowEquivSubspace A (t := 1)
  let eₖ := LinFlat.belowEquivSubspace A (t := k)
  let eτ := LinFlat.belowEquivSubspace A (t := n - 1)
  let LR : A.Below k := ⟨R, hRA⟩
  change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
    Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator (e₁.symm q).1 (eτ.symm τ).1 R
  have hqtr :
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (e₁.symm q).1 R := by
    have hInd := belowPointIndicator (A := A) (eₖ LR) q
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
    have hRback := eₖ.symm_apply_apply LR
    have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
      (congrArg Subtype.val hRback)
    rw [hRcar] at hInd
    exact hInd.symm
  have hτtr :
      Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator (eτ.symm τ).1 R := by
    exact belowHyperplaneIndicator τ R hRA
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator]
  have hq' := hqtr
  have hτ' := hτtr
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] at hq' hτ'
  by_cases hqL : q.carrier ≤ (eₖ LR).carrier
  · have hqR : (e₁.symm q).1.carrier ≤ R.carrier := by
      by_contra hnot
      simp [hqL, hnot] at hq'
    by_cases hτL : (eₖ LR).carrier ≤ τ.carrier
    · have hτR : R.carrier ≤ (eτ.symm τ).1.carrier := by
        by_contra hnot
        simp [hτL, hnot] at hτ'
      simp [hqL, hqR, hτL, hτR]
    · have hτR : ¬R.carrier ≤ (eτ.symm τ).1.carrier := by
        intro hnot
        simp [hτL, hnot] at hτ'
      simp [hqL, hqR, hτL, hτR]
  · have hqR : ¬((e₁.symm q).1.carrier ≤ R.carrier) := by
      intro hnot
      simp [hqL, hnot] at hq'
    by_cases hτL : (eₖ LR).carrier ≤ τ.carrier
    · have hτR : R.carrier ≤ (eτ.symm τ).1.carrier := by
        by_contra hnot
        simp [hτL, hnot] at hτ'
      simp [hqL, hqR, hτL, hτR]
    · have hτR : ¬R.carrier ≤ (eτ.symm τ).1.carrier := by
        intro hnot
        simp [hτL, hnot] at hτ'
      simp [hqL, hqR, hτL, hτR]

/-- Ambient points outside `A` are incident with no subflat of `A`, so a sum over all points of
the incidences with a subflat of `A` may be restricted to the points of `A`. -/
lemma pointIndicator_sum_restrict [Fintype V] {n k : ℕ} {A : LinFlat (ZMod 2) V n}
    {S : LinFlat (ZMod 2) V k} (hSA : S.carrier ≤ A.carrier)
    (g : LinFlat (ZMod 2) V 1 → ℝ) :
    (∑ p : LinFlat (ZMod 2) V 1,
        g p * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p S) =
      ∑ p : A.Below 1, g p.1 * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p.1 S := by
  classical
  let s : Finset (LinFlat (ZMod 2) V 1) :=
    Finset.univ.filter (fun p => p.carrier ≤ A.carrier)
  have hs :
      (∑ p : LinFlat (ZMod 2) V 1,
          g p * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p S) =
        s.sum (fun p => g p * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p S) := by
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro p hp
      simp [s] at hp ⊢
    · intro p hp
      have hnotA : ¬p.carrier ≤ A.carrier := by
        simpa [s] using hp
      have hnotS : ¬p.carrier ≤ S.carrier := fun hpS => hnotA (le_trans hpS hSA)
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hnotS]
    · intro p hp
      rfl
  rw [hs]
  have hsub :
      s.sum (fun p : LinFlat (ZMod 2) V 1 =>
          g p * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p S) =
        ∑ p : {p : LinFlat (ZMod 2) V 1 // p.carrier ≤ A.carrier},
          g p.1 * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p.1 S := by
    exact Finset.sum_subtype s (by intro p; simp [s]) _
  simpa [LinFlat.Below] using hsub

/-- The restriction lemma of the paper: the restriction of a Boolean degree-1 function on
isotropic `k`-spaces to the `k`-subspaces of a maximal isotropic flat is a Boolean degree-1
function of the Grassmann graph of that flat. -/
theorem isBooleanDegreeOne_restrictToMaximal
    [Fintype V] {n k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
        (fun p : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) p ∘ toLinFlat (Q := Q) (k := k)) f) :
    IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := A.carrier) (k := k))
      (restrictToMaximal A hA f) := by
  classical
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let e₁ := LinFlat.belowEquivSubspace A (t := 1)
  let eₖ := LinFlat.belowEquivSubspace A (t := k)
  let coeffA : LinFlat (ZMod 2) A.carrier 1 → ℝ := fun p => coeff (e₁.symm p).1
  refine ⟨fun L => ?_, c, coeffA, ?_⟩
  · exact hbool (maximalFlatRestriction A hA L)
  · intro L
    let S : LinFlat (ZMod 2) V k := (eₖ.symm L).1
    have hSA : S.carrier ≤ A.carrier := (eₖ.symm L).2
    have hsum := pointIndicator_sum_restrict (A := A) hSA coeff
    have hreindex :
        (∑ p : A.Below 1,
            coeff p.1 * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p.1 S) =
          ∑ p : LinFlat (ZMod 2) A.carrier 1,
            coeff (e₁.symm p).1 *
              Grassmann.DegreeOne.GrassmannGraph.pointIndicator (e₁.symm p).1 S := by
      apply Fintype.sum_equiv e₁
      intro p
      simp [e₁]
    calc
      restrictToMaximal A hA f L = f (maximalFlatRestriction A hA L) := rfl
      _ = c + ∑ p : LinFlat (ZMod 2) V 1,
          coeff p * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p S := by
        rw [heq]
        simp [Function.comp_def, maximalFlatRestriction, eₖ, S, toLinFlat]
      _ = c + ∑ p : A.Below 1,
          coeff p.1 * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p.1 S := by rw [hsum]
      _ = c + ∑ p : LinFlat (ZMod 2) A.carrier 1,
          coeff (e₁.symm p).1 * Grassmann.DegreeOne.GrassmannGraph.pointIndicator (e₁.symm p).1 S := by
        rw [hreindex]
      _ = c + ∑ p : LinFlat (ZMod 2) A.carrier 1,
          coeffA p * Grassmann.DegreeOne.GrassmannGraph.pointIndicator p L := by
        apply congrArg (c + ·)
        apply Finset.sum_congr rfl
        intro p hp
        rw [belowPointIndicator (A := A) L p]

/-- The polar form vanishes on every pair of vectors of a totally isotropic submodule.  Used in
the exchange of maximal flats below. -/
lemma polarBilin_eq_zero_of_isotropic {Q : QuadraticForm (ZMod 2) V}
    {S : Submodule (ZMod 2) V} (hS : IsIsotropicSubmodule Q S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    Q.polarBilin x y = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  have hxy := hS (x + y) (S.add_mem hx hy)
  rw [hxy, hS x hx, hS y hy]
  simp

/-- If `dim V = 2n` and `Q` is nondegenerate, a totally isotropic `n`-flat equals its orthogonal
for the polar form.  The proof uses the rank formula with the quadratic radical: the
intersection with the polar kernel lies in the quadratic radical and hence is zero. -/
lemma isotropic_orthogonal_eq [FiniteDimensional (ZMod 2) V] {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V)
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier)
    (hQ : Q.Nondegenerate) :
    (let B : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin; B.orthogonal A.carrier) =
      A.carrier := by
  let B : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin
  change B.orthogonal A.carrier = A.carrier
  have hle : A.carrier ≤ B.orthogonal A.carrier := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    exact polarBilin_eq_zero_of_isotropic hA hy hx
  have hker : A.carrier ⊓ LinearMap.ker B = ⊥ := by
    apply bot_unique
    intro x hx
    have hrad : x ∈ Q.radical := by
      refine ⟨hA x hx.1, ?_⟩
      change Q.polarBilin x = 0
      exact hx.2
    rw [← hQ.radical_eq_bot]
    exact hrad
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) A.carrier
  rw [hker, finrank_bot, add_zero] at hdim
  rw [A.finrank_eq, hV] at hdim
  have horthfin : Module.finrank (ZMod 2) (B.orthogonal A.carrier) = n := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (by simpa [A.finrank_eq] using horthfin.symm)).symm

/-- One exchange step in the dual polar graph.  Given distinct maximal isotropic flats `A` and
`B`, both through `p`, there is a maximal isotropic flat through `p`, adjacent to `A`, whose
intersection with `B` is strictly larger.  The kernel of the polar functional of a vector of
`B \ A` gives the common `(n - 1)`-flat that replaces one direction of `A`. -/
lemma exists_isotropic_adjacent_with_larger_intersection [FiniteDimensional (ZMod 2) V] {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : Q.Nondegenerate)
    (A B : LinFlat (ZMod 2) V n)
    (hA : IsIsotropicSubmodule Q A.carrier)
    (hB : IsIsotropicSubmodule Q B.carrier)
    (p : LinFlat (ZMod 2) V 1)
    (hpA : p.carrier ≤ A.carrier) (hpB : p.carrier ≤ B.carrier)
    (hne : A ≠ B) :
    ∃ A' : LinFlat (ZMod 2) V n,
      IsIsotropicSubmodule Q A'.carrier ∧
        p.carrier ≤ A'.carrier ∧
        LinFlat.Adjacent A A' ∧
        Module.finrank (ZMod 2) (A.carrier ⊓ B.carrier : Submodule (ZMod 2) V) <
          Module.finrank (ZMod 2) (A'.carrier ⊓ B.carrier : Submodule (ZMod 2) V) := by
  classical
  let Bform : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin
  have hAorth : Bform.orthogonal A.carrier = A.carrier := by
    exact isotropic_orthogonal_eq hV Q A hA hQ
  have hBnotle : ¬ B.carrier ≤ A.carrier := by
    intro hBA
    apply hne
    apply LinFlat.ext
    exact (Submodule.eq_of_le_of_finrank_eq hBA (by
      simp [A.finrank_eq, B.finrank_eq])).symm
  obtain ⟨b, hbB, hbA⟩ : ∃ b : V, b ∈ B.carrier ∧ b ∉ A.carrier := by
    by_contra hnone
    apply hBnotle
    intro b hb
    by_contra hba
    exact hnone ⟨b, hb, hba⟩
  let f : A.carrier →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => Bform (a : V) b
      map_add' := by
        intro x y
        change Bform ((x : V) + (y : V)) b = Bform (x : V) b + Bform (y : V) b
        rw [map_add]
        simp only [LinearMap.add_apply]
      map_smul' := by
        intro c x
        change Bform (c • (x : V)) b = c • Bform (x : V) b
        rw [map_smul]
        simp only [LinearMap.smul_apply] }
  have hfne : f ≠ 0 := by
    intro hf
    have hborth : b ∈ Bform.orthogonal A.carrier := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro a ha
      have hz : f ⟨a, ha⟩ = 0 := by
        rw [hf]
        rfl
      exact hz
    have : b ∈ A.carrier := by
      rw [← hAorth]
      exact hborth
    exact hbA this
  rcases DFunLike.ne_iff.mp hfne with ⟨a, ha⟩
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(y / f a) • a, ?_⟩
    have hscale : y / f a * f a = y := div_mul_cancel₀ y ha
    simp [map_smul, hscale]
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrank : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [hrank, A.finrank_eq] at hsum
  have hkerfin : Module.finrank (ZMod 2) (LinearMap.ker f) = n - 1 := by omega
  let Hcarrier : Submodule (ZMod 2) V :=
    (LinearMap.ker f).map A.carrier.subtype
  have hHfin : Module.finrank (ZMod 2) Hcarrier = n - 1 := by
    rw [Submodule.finrank_map_subtype_eq, hkerfin]
  let I : Submodule (ZMod 2) V := A.carrier ⊓ B.carrier
  have hI_le_H : I ≤ Hcarrier := by
    intro x hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    change Bform x b = 0
    exact polarBilin_eq_zero_of_isotropic hB hx.2 hbB
  have hbnotH : b ∉ Hcarrier := by
    intro hbH
    exact hbA (by
      rcases hbH with ⟨a, _ha, rfl⟩
      exact a.2)
  let H : LinFlat (ZMod 2) V (n - 1) := { carrier := Hcarrier, finrank_eq := hHfin }
  let A'carrier : Submodule (ZMod 2) V :=
    Hcarrier ⊔ Submodule.span (ZMod 2) ({b} : Set V)
  have hA'fin : Module.finrank (ZMod 2) A'carrier = n := by
    rw [Submodule.finrank_sup_span_singleton hbnotH, hHfin]
    omega
  let A' : LinFlat (ZMod 2) V n := { carrier := A'carrier, finrank_eq := hA'fin }
  have hHleA' : Hcarrier ≤ A'carrier := le_sup_left
  have hbA' : b ∈ A'.carrier := by
    change b ∈ Hcarrier ⊔ Submodule.span (ZMod 2) ({b} : Set V)
    exact (show Submodule.span (ZMod 2) ({b} : Set V) ≤
      Hcarrier ⊔ Submodule.span (ZMod 2) ({b} : Set V) from le_sup_right)
      (Submodule.mem_span_singleton_self b)
  have hneA' : A' ≠ A := by
    intro heq
    apply hbA
    rw [← heq]
    exact hbA'
  have hadj : LinFlat.Adjacent A A' :=
    LinFlat.adjacent_of_common_pred_subflat_of_ne A A' H
      (show Hcarrier ≤ A.carrier from by
        intro x hx
        rcases hx with ⟨a, _ha, rfl⟩
        exact a.2)
      hHleA'
      (fun heq => hneA' heq.symm)
  have hA'iso : IsIsotropicSubmodule Q A'.carrier := by
    intro x hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
    rw [← huv]
    have huA : u ∈ A.carrier := by
      rcases hu with ⟨a, _ha, rfl⟩
      exact a.2
    have huQ : Q u = 0 := hA u huA
    have hvQ : Q (t • b) = 0 := by
      rw [Q.map_smul, hB b hbB]
      simp
    have huvQ : Q.polarBilin u (t • b) = 0 := by
      rw [map_smul]
      have hub : Q.polarBilin u b = 0 := by
        rcases hu with ⟨a, ha, rfl⟩
        exact ha
      simp [hub]
    have huvQ' : QuadraticMap.polar (Q : V → ZMod 2) u (t • b) = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using huvQ
    rw [QuadraticMap.map_add Q, huQ, hvQ, huvQ']
    simp
  have hpH : p.carrier ≤ Hcarrier := by
    intro x hx
    exact hI_le_H ⟨hpA hx, hpB hx⟩
  have hpA' : p.carrier ≤ A'.carrier := le_trans hpH hHleA'
  have hIspan_le_inter :
      I ⊔ Submodule.span (ZMod 2) ({b} : Set V) ≤ A'.carrier ⊓ B.carrier := by
    apply sup_le
    · exact le_inf (le_trans hI_le_H hHleA') (show I ≤ B.carrier from inf_le_right)
    · apply le_inf
      · exact le_sup_right
      · exact Submodule.span_le.mpr (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst x
          exact hbB)
  have hIspanfin :
      Module.finrank (ZMod 2) (I ⊔ Submodule.span (ZMod 2) ({b} : Set V) :
        Submodule (ZMod 2) V) =
        Module.finrank (ZMod 2) I + 1 := by
    exact Submodule.finrank_sup_span_singleton (fun hbI => hbA hbI.1)
  have hleint : Module.finrank (ZMod 2) (I ⊔ Submodule.span (ZMod 2) ({b} : Set V) :
      Submodule (ZMod 2) V) ≤
      Module.finrank (ZMod 2) (A'.carrier ⊓ B.carrier : Submodule (ZMod 2) V) :=
    Submodule.finrank_mono hIspan_le_inter
  refine ⟨A', hA'iso, hpA', hadj, ?_⟩
  change Module.finrank (ZMod 2) I <
      Module.finrank (ZMod 2) (A'.carrier ⊓ B.carrier : Submodule (ZMod 2) V)
  rw [hIspanfin] at hleint
  omega

/-- The maximal totally isotropic `n`-flats containing the point `p`: the vertices of the dual
polar graph through `p`. -/
def MaximalIsotropicThroughPoint (Q : QuadraticForm (ZMod 2) V)
    (p : LinFlat (ZMod 2) V 1) (n : ℕ) : Type _ :=
  {A : LinFlat (ZMod 2) V n //
    IsIsotropicSubmodule Q A.carrier ∧ p.carrier ≤ A.carrier}

set_option maxHeartbeats 500000 in
/-- The maximal isotropic flats through `p` are connected by edges `dim (A ∩ B) = n - 1`.  The
paper argues through the quotient by `p`; here the connectivity is proved by induction on the
intersection, with `exists_isotropic_adjacent_with_larger_intersection` as the step. -/
lemma maximal_isotropic_through_point_walk_connected
    [FiniteDimensional (ZMod 2) V] {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (A B : MaximalIsotropicThroughPoint Q p n) :
    FiniteGraph.Walk
      (fun X Y : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent X.1 Y.1) A B := by
  let m (X : MaximalIsotropicThroughPoint Q p n) : ℕ :=
    n - Module.finrank (ZMod 2)
      (X.1.carrier ⊓ B.1.carrier : Submodule (ZMod 2) V)
  have haux : ∀ d : ℕ, ∀ X : MaximalIsotropicThroughPoint Q p n, m X = d →
      FiniteGraph.Walk
        (fun X Y : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent X.1 Y.1) X B := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro X hmX
        by_cases hXB : X.1 = B.1
        · have hXB' : X = B := Subtype.ext hXB
          subst B
          exact FiniteGraph.Walk.nil X
        · obtain ⟨X', hX'iso, hpX', hXX', hlt⟩ :=
            exists_isotropic_adjacent_with_larger_intersection hV Q hQ.1
              X.1 B.1 X.2.1 B.2.1 p X.2.2 B.2.2 hXB
          let X'' : MaximalIsotropicThroughPoint Q p n :=
            ⟨X', ⟨hX'iso, hpX'⟩⟩
          have hXle : Module.finrank (ZMod 2)
              (X.1.carrier ⊓ B.1.carrier : Submodule (ZMod 2) V) ≤ n := by
            simpa [X.1.finrank_eq] using
              Submodule.finrank_mono
                (show (X.1.carrier ⊓ B.1.carrier : Submodule (ZMod 2) V) ≤ X.1.carrier from inf_le_left)
          have hX'le : Module.finrank (ZMod 2)
              (X'.carrier ⊓ B.1.carrier : Submodule (ZMod 2) V) ≤ n := by
            simpa [X'.finrank_eq] using
              Submodule.finrank_mono
                (show (X'.carrier ⊓ B.1.carrier : Submodule (ZMod 2) V) ≤ X'.carrier from inf_le_left)
          have hmd : n - Module.finrank (ZMod 2)
              (X.1.carrier ⊓ B.1.carrier : Submodule (ZMod 2) V) = d := by
            simpa [m] using hmX
          have hm_lt : m X'' < d := by
            change n - Module.finrank (ZMod 2)
              (X'.carrier ⊓ B.1.carrier : Submodule (ZMod 2) V) < d
            rw [← hmd]
            omega
          have htail : FiniteGraph.Walk
              (fun X Y : MaximalIsotropicThroughPoint Q p n =>
                LinFlat.Adjacent X.1 Y.1) X'' B := by
            apply ih (m X'') hm_lt X''
            rfl
          exact @FiniteGraph.Walk.cons (MaximalIsotropicThroughPoint Q p n)
            (fun U W => LinFlat.Adjacent U.1 W.1) X X'' B hXX' htail
  exact haux (m A) A rfl

/-- A maximal isotropic flat can be exchanged toward any isotropic subflat, not only toward a
second maximal flat through a fixed point: there is an adjacent maximal isotropic flat meeting
the subflat in more. -/
lemma exists_isotropic_adjacent_with_larger_isotropic_intersection
    [FiniteDimensional (ZMod 2) V] {n d : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : Q.Nondegenerate)
    (A : LinFlat (ZMod 2) V n) (T : LinFlat (ZMod 2) V d)
    (hA : IsIsotropicSubmodule Q A.carrier)
    (hT : IsIsotropicSubmodule Q T.carrier)
    (hnot : ¬T.carrier ≤ A.carrier) :
    ∃ A' : LinFlat (ZMod 2) V n,
      IsIsotropicSubmodule Q A'.carrier ∧
        LinFlat.Adjacent A A' ∧
        Module.finrank (ZMod 2) (A.carrier ⊓ T.carrier : Submodule (ZMod 2) V) <
          Module.finrank (ZMod 2) (A'.carrier ⊓ T.carrier : Submodule (ZMod 2) V) := by
  classical
  let Bform : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin
  have hAorth : Bform.orthogonal A.carrier = A.carrier := by
    exact isotropic_orthogonal_eq hV Q A hA hQ
  obtain ⟨b, hbT, hbA⟩ : ∃ b : V, b ∈ T.carrier ∧ b ∉ A.carrier := by
    by_contra hnone
    apply hnot
    intro b hb
    by_contra hba
    exact hnone ⟨b, hb, hba⟩
  let φ : A.carrier →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => Bform (a : V) b
      map_add' := by
        intro x y
        change Bform ((x : V) + (y : V)) b = Bform (x : V) b + Bform (y : V) b
        rw [map_add]
        simp only [LinearMap.add_apply]
      map_smul' := by
        intro c x
        change Bform (c • (x : V)) b = c • Bform (x : V) b
        rw [map_smul]
        simp only [LinearMap.smul_apply] }
  have hφne : φ ≠ 0 := by
    intro hφ
    have hborth : b ∈ Bform.orthogonal A.carrier := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro a ha
      have hz : φ ⟨a, ha⟩ = 0 := by
        rw [hφ]
        rfl
      exact hz
    have : b ∈ A.carrier := by
      rw [← hAorth]
      exact hborth
    exact hbA this
  rcases DFunLike.ne_iff.mp hφne with ⟨a, ha⟩
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨(y / φ a) • a, ?_⟩
    have hscale : y / φ a * φ a = y := div_mul_cancel₀ y ha
    simp [map_smul, hscale]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrank : Module.finrank (ZMod 2) (LinearMap.range φ) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrank, A.finrank_eq] at hsum
  have hkerfin : Module.finrank (ZMod 2) (LinearMap.ker φ) = n - 1 := by omega
  let Hcarrier : Submodule (ZMod 2) V :=
    (LinearMap.ker φ).map A.carrier.subtype
  have hHfin : Module.finrank (ZMod 2) Hcarrier = n - 1 := by
    rw [Submodule.finrank_map_subtype_eq, hkerfin]
  let I : Submodule (ZMod 2) V := A.carrier ⊓ T.carrier
  have hI_le_H : I ≤ Hcarrier := by
    intro x hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    change Bform x b = 0
    exact polarBilin_eq_zero_of_isotropic hT hx.2 hbT
  have hbnotH : b ∉ Hcarrier := by
    intro hbH
    exact hbA (by
      rcases hbH with ⟨a, _ha, rfl⟩
      exact a.2)
  let H : LinFlat (ZMod 2) V (n - 1) := { carrier := Hcarrier, finrank_eq := hHfin }
  let A'carrier : Submodule (ZMod 2) V :=
    Hcarrier ⊔ Submodule.span (ZMod 2) ({b} : Set V)
  have hA'fin : Module.finrank (ZMod 2) A'carrier = n := by
    rw [Submodule.finrank_sup_span_singleton hbnotH, hHfin]
    omega
  let A' : LinFlat (ZMod 2) V n := { carrier := A'carrier, finrank_eq := hA'fin }
  have hHleA' : Hcarrier ≤ A'carrier := le_sup_left
  have hbA' : b ∈ A'.carrier := by
    change b ∈ Hcarrier ⊔ Submodule.span (ZMod 2) ({b} : Set V)
    exact (show Submodule.span (ZMod 2) ({b} : Set V) ≤
      Hcarrier ⊔ Submodule.span (ZMod 2) ({b} : Set V) from le_sup_right)
      (Submodule.mem_span_singleton_self b)
  have hneA' : A' ≠ A := by
    intro heq
    apply hbA
    rw [← heq]
    exact hbA'
  have hadj : LinFlat.Adjacent A A' :=
    LinFlat.adjacent_of_common_pred_subflat_of_ne A A' H
      (show Hcarrier ≤ A.carrier from by
        intro x hx
        rcases hx with ⟨a, _ha, rfl⟩
        exact a.2)
      hHleA'
      (fun heq => hneA' heq.symm)
  have hA'iso : IsIsotropicSubmodule Q A'.carrier := by
    intro x hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
    rw [← huv]
    have huA : u ∈ A.carrier := by
      rcases hu with ⟨a, _ha, rfl⟩
      exact a.2
    have huQ : Q u = 0 := hA u huA
    have hvQ : Q (t • b) = 0 := by
      rw [Q.map_smul, hT b hbT]
      simp
    have huvQ : Q.polarBilin u (t • b) = 0 := by
      rw [map_smul]
      have hub : Q.polarBilin u b = 0 := by
        rcases hu with ⟨a, ha, rfl⟩
        exact ha
      simp [hub]
    have huvQ' : QuadraticMap.polar (Q : V → ZMod 2) u (t • b) = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using huvQ
    rw [QuadraticMap.map_add Q, huQ, hvQ, huvQ']
    simp
  have hIspan_le_inter :
      I ⊔ Submodule.span (ZMod 2) ({b} : Set V) ≤ A'.carrier ⊓ T.carrier := by
    apply sup_le
    · exact le_inf (le_trans hI_le_H hHleA') (show I ≤ T.carrier from inf_le_right)
    · apply le_inf
      · exact le_sup_right
      · exact Submodule.span_le.mpr (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst x
          exact hbT)
  have hIspanfin :
      Module.finrank (ZMod 2) (I ⊔ Submodule.span (ZMod 2) ({b} : Set V) :
        Submodule (ZMod 2) V) =
        Module.finrank (ZMod 2) I + 1 := by
    exact Submodule.finrank_sup_span_singleton (fun hbI => hbA hbI.1)
  have hleint : Module.finrank (ZMod 2) (I ⊔ Submodule.span (ZMod 2) ({b} : Set V) :
      Submodule (ZMod 2) V) ≤
      Module.finrank (ZMod 2) (A'.carrier ⊓ T.carrier : Submodule (ZMod 2) V) :=
    Submodule.finrank_mono hIspan_le_inter
  refine ⟨A', hA'iso, hadj, ?_⟩
  change Module.finrank (ZMod 2) I <
      Module.finrank (ZMod 2) (A'.carrier ⊓ T.carrier : Submodule (ZMod 2) V)
  rw [hIspanfin] at hleint
  omega

/-- Every isotropic subflat lies in a maximal isotropic flat.  The proof applies
`exists_isotropic_adjacent_with_larger_isotropic_intersection` until the subflat is contained in
the maximal flat. -/
lemma exists_maximal_isotropic_containing [Fintype V]
    [FiniteDimensional (ZMod 2) V] {n d : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (T : LinFlat (ZMod 2) V d) (hT : IsIsotropicSubmodule Q T.carrier) :
    ∃ A : LinFlat (ZMod 2) V n, IsIsotropicSubmodule Q A.carrier ∧
      T.carrier ≤ A.carrier := by
  obtain ⟨A₀, hA₀⟩ := hQ.2
  let m (A : LinFlat (ZMod 2) V n) : ℕ :=
    n - Module.finrank (ZMod 2) (A.carrier ⊓ T.carrier : Submodule (ZMod 2) V)
  have haux : ∀ r : ℕ, ∀ A : LinFlat (ZMod 2) V n,
      IsIsotropicSubmodule Q A.carrier → m A = r →
      ∃ B : LinFlat (ZMod 2) V n, IsIsotropicSubmodule Q B.carrier ∧
        T.carrier ≤ B.carrier := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
        intro A hA hmA
        by_cases hTA : T.carrier ≤ A.carrier
        · exact ⟨A, hA, hTA⟩
        · obtain ⟨A', hA'iso, _hAA', hlt⟩ :=
            exists_isotropic_adjacent_with_larger_isotropic_intersection
              hV Q hQ.1 A T hA hT hTA
          have hA_le : Module.finrank (ZMod 2)
              (A.carrier ⊓ T.carrier : Submodule (ZMod 2) V) ≤ n := by
            simpa [A.finrank_eq] using Submodule.finrank_mono
              (show (A.carrier ⊓ T.carrier : Submodule (ZMod 2) V) ≤ A.carrier from inf_le_left)
          have hA'_le : Module.finrank (ZMod 2)
              (A'.carrier ⊓ T.carrier : Submodule (ZMod 2) V) ≤ n := by
            simpa [A'.finrank_eq] using Submodule.finrank_mono
              (show (A'.carrier ⊓ T.carrier : Submodule (ZMod 2) V) ≤ A'.carrier from inf_le_left)
          have hm_lt : m A' < r := by
            change n - Module.finrank (ZMod 2)
              (A'.carrier ⊓ T.carrier : Submodule (ZMod 2) V) < r
            have hmd : n - Module.finrank (ZMod 2)
                (A.carrier ⊓ T.carrier : Submodule (ZMod 2) V) = r := by
              simpa [m] using hmA
            rw [← hmd]
            omega
          exact ih (m A') hm_lt A' hA'iso rfl
  exact haux (m A₀) A₀ hA₀ rfl

/-- A maximal isotropic flat can be exchanged toward an arbitrary isotropic point.  The kernel
of the polar functional of that point gives the common `(n - 1)`-flat, and adjoining the point
gives the adjacent maximal flat. -/
lemma exists_isotropic_adjacent_containing_point
    [Fintype V] [FiniteDimensional (ZMod 2) V] {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (B : LinFlat (ZMod 2) V n) (hB : IsIsotropicSubmodule Q B.carrier)
    (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) :
    ∃ B' : LinFlat (ZMod 2) V n,
      IsIsotropicSubmodule Q B'.carrier ∧ p.carrier ≤ B'.carrier ∧
        (B' = B ∨ LinFlat.Adjacent B B') := by
  by_cases hpB : p.carrier ≤ B.carrier
  · exact ⟨B, hB, hpB, Or.inl rfl⟩
  have hpnebot : p.carrier ≠ (⊥ : Submodule (ZMod 2) V) := by
    intro hpbot
    have hdim := p.finrank_eq
    rw [hpbot, finrank_bot] at hdim
    omega
  obtain ⟨v, hvp, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (p := p.carrier) hpnebot
  have hspanle : Submodule.span (ZMod 2) ({v} : Set V) ≤ p.carrier :=
    (Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp
  have hspan : Submodule.span (ZMod 2) ({v} : Set V) = p.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq hspanle
    rw [finrank_span_singleton hv0, p.finrank_eq]
  have hpspan : p.carrier = Submodule.span (ZMod 2) ({v} : Set V) := hspan.symm
  let Bform : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin
  let ℓ : B.carrier →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => Bform (x : V) v
      map_add' := by
        intro x y
        change Bform ((x : V) + (y : V)) v = Bform (x : V) v + Bform (y : V) v
        rw [map_add]
        simp only [LinearMap.add_apply]
      map_smul' := by
        intro c x
        change Bform (c • (x : V)) v = c • Bform (x : V) v
        rw [map_smul]
        simp only [LinearMap.smul_apply] }
  have hℓne : ℓ ≠ 0 := by
    intro hzero
    have hvorth : v ∈ Bform.orthogonal B.carrier := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx
      have hz : ℓ ⟨x, hx⟩ = 0 := by
        rw [hzero]
        rfl
      exact hz
    have hvB : v ∈ B.carrier := by
      rw [← isotropic_orthogonal_eq hV Q B hB hQ.1]
      exact hvorth
    apply hpB
    rw [hpspan]
    exact (Submodule.span_singleton_le_iff_mem v B.carrier).2 hvB
  rcases DFunLike.ne_iff.mp hℓne with ⟨x, hx⟩
  have hsurj : Function.Surjective ℓ := by
    intro y
    refine ⟨(y / ℓ x) • x, ?_⟩
    have hscale : y / ℓ x * ℓ x = y := div_mul_cancel₀ y hx
    simp [map_smul, hscale]
  have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrank : Module.finrank (ZMod 2) (LinearMap.range ℓ) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hsum := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [hrank, B.finrank_eq] at hsum
  have hkerfin : Module.finrank (ZMod 2) (LinearMap.ker ℓ) = n - 1 := by omega
  let Hcarrier : Submodule (ZMod 2) V :=
    (LinearMap.ker ℓ).map B.carrier.subtype
  have hHfin : Module.finrank (ZMod 2) Hcarrier = n - 1 := by
    rw [Submodule.finrank_map_subtype_eq, hkerfin]
  let B'carrier : Submodule (ZMod 2) V :=
    Hcarrier ⊔ Submodule.span (ZMod 2) ({v} : Set V)
  have hvnotH : v ∉ Hcarrier := by
    intro hvH
    rcases hvH with ⟨x, hx, hxeq⟩
    have hvB : v ∈ B.carrier := hxeq ▸ x.property
    apply hpB
    rw [hpspan]
    exact (Submodule.span_singleton_le_iff_mem v B.carrier).2 hvB
  have hB'fin : Module.finrank (ZMod 2) B'carrier = n := by
    rw [Submodule.finrank_sup_span_singleton hvnotH, hHfin]
    omega
  let B' : LinFlat (ZMod 2) V n := { carrier := B'carrier, finrank_eq := hB'fin }
  have hHleB : Hcarrier ≤ B.carrier := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    exact hxy ▸ y.property
  have hHleB' : Hcarrier ≤ B'.carrier := le_sup_left
  have hvB' : v ∈ B'.carrier := by
    exact (show Submodule.span (ZMod 2) ({v} : Set V) ≤ B'carrier from le_sup_right)
      (Submodule.mem_span_singleton_self v)
  have hpB' : p.carrier ≤ B'.carrier := by
    rw [hpspan]
    exact (Submodule.span_singleton_le_iff_mem v B'.carrier).2 hvB'
  have hneB' : B' ≠ B := by
    intro heq
    apply hpB
    rw [← heq]
    exact hpB'
  have hadj : LinFlat.Adjacent B B' :=
    LinFlat.adjacent_of_common_pred_subflat_of_ne B B'
      { carrier := Hcarrier, finrank_eq := hHfin }
      hHleB hHleB'
      (by intro heq; exact hneB' heq.symm)
  have hB'iso : IsIsotropicSubmodule Q B'.carrier := by
    intro z hz
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨u, hu, w, hw, huz⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    rw [← huz]
    have huB : u ∈ B.carrier := hHleB hu
    have huQ : Q u = 0 := hB u huB
    have hvQ : Q (t • v) = 0 := by
      rw [Q.map_smul, hp v hvp]
      simp
    have huvQ : Q.polarBilin u (t • v) = 0 := by
      rw [map_smul]
      have huv : Q.polarBilin u v = 0 := by
        rcases hu with ⟨x, hx, rfl⟩
        exact (show ℓ x = 0 from hx)
      simp [huv]
    have huvQ' : QuadraticMap.polar (Q : V → ZMod 2) u (t • v) = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using huvQ
    rw [QuadraticMap.map_add Q, huQ, hvQ, huvQ']
    simp
  exact ⟨B', hB'iso, hpB', Or.inr hadj⟩

/-- The graph of maximal isotropic flats, with adjacency `dim (A ∩ B) = n - 1`, is connected.
One step to a maximal flat through a common point reduces an arbitrary pair to
`maximal_isotropic_through_point_walk_connected`. -/
theorem maximal_isotropic_walk_connected
    [Fintype V] [FiniteDimensional (ZMod 2) V] {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (hn : 1 ≤ n)
    (A B : LinFlat (ZMod 2) V n)
    (hA : IsIsotropicSubmodule Q A.carrier)
    (hB : IsIsotropicSubmodule Q B.carrier) :
    FiniteGraph.Walk
      (fun X Y : LinFlat (ZMod 2) V n => LinFlat.Adjacent X Y) A B := by
  let Z : LinFlat (ZMod 2) V 0 := {
    carrier := ⊥
    finrank_eq := by simp
  }
  let Atop : LinFlat (ZMod 2) V (1 + (n - 1)) := {
    carrier := A.carrier
    finrank_eq := by rw [A.finrank_eq]; omega
  }
  obtain ⟨p, _hpZ, hpA⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
    (K := ZMod 2) (V := V) (r := 0) (k := 1) (d := n - 1)
    Z Atop bot_le (by omega)
  have hpA' : p.carrier ≤ A.carrier := by simpa [Atop] using hpA
  have hpIso : IsIsotropicSubmodule Q p.carrier :=
    isIsotropicSubmodule_mono hA hpA'
  obtain ⟨B', hB'iso, hpB', hB'eq | hB'adj⟩ :=
    exists_isotropic_adjacent_containing_point hV Q hQ B hB p hpIso
  · subst B'
    let X : MaximalIsotropicThroughPoint Q p n := ⟨A, hA, hpA'⟩
    let Y : MaximalIsotropicThroughPoint Q p n := ⟨B, hB, hpB'⟩
    have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p X Y
    have mapWalk : ∀ {X Y : MaximalIsotropicThroughPoint Q p n},
        FiniteGraph.Walk
          (fun U W : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent U.1 W.1) X Y →
        FiniteGraph.Walk
          (fun U W : LinFlat (ZMod 2) V n => LinFlat.Adjacent U W) X.1 Y.1 := by
      intro X Y hwalk
      induction hwalk with
      | nil X => exact FiniteGraph.Walk.nil X.1
      | cons hXY rest ih => exact FiniteGraph.Walk.cons hXY ih
    exact mapWalk hwalk
  · let X : MaximalIsotropicThroughPoint Q p n := ⟨A, hA, hpA'⟩
    let Y : MaximalIsotropicThroughPoint Q p n := ⟨B', hB'iso, hpB'⟩
    have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p X Y
    have mapWalk : ∀ {X Y : MaximalIsotropicThroughPoint Q p n},
        FiniteGraph.Walk
          (fun U W : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent U.1 W.1) X Y →
        FiniteGraph.Walk
          (fun U W : LinFlat (ZMod 2) V n => LinFlat.Adjacent U W) X.1 Y.1 := by
      intro X Y hwalk
      induction hwalk with
      | nil X => exact FiniteGraph.Walk.nil X.1
      | cons hXY rest ih => exact FiniteGraph.Walk.cons hXY ih
    have hmap := mapWalk hwalk
    have hB'adj' : LinFlat.Adjacent B' B :=
      (LinFlat.adjacent_comm B B').mp hB'adj
    have append_walk : ∀ {X Y Z : LinFlat (ZMod 2) V n},
        FiniteGraph.Walk
          (fun U W : LinFlat (ZMod 2) V n => LinFlat.Adjacent U W) X Y →
        FiniteGraph.Walk
          (fun U W : LinFlat (ZMod 2) V n => LinFlat.Adjacent U W) Y Z →
        FiniteGraph.Walk
          (fun U W : LinFlat (ZMod 2) V n => LinFlat.Adjacent U W) X Z := by
      intro X Y Z h₁ h₂
      induction h₁ with
      | nil X => exact h₂
      | cons hXY rest ih => exact FiniteGraph.Walk.cons hXY (ih h₂)
    exact append_walk hmap (FiniteGraph.Walk.cons hB'adj' (FiniteGraph.Walk.nil B))

/-- The maximal totally isotropic `n`-flats of `Q`, as a subtype carrying the isotropy proof.
The connectivity theorem below walks through this type, so that the local classification can be
invoked at every intermediate maximal flat. -/
def MaximalIsotropic (Q : QuadraticForm (ZMod 2) V) (n : ℕ) :=
  {A : LinFlat (ZMod 2) V n // IsIsotropicSubmodule Q A.carrier}

set_option maxHeartbeats 500000 in
theorem maximal_isotropic_subtype_walk_connected
    [Fintype V] [FiniteDimensional (ZMod 2) V] {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (hn : 1 ≤ n)
    (A B : MaximalIsotropic Q n) :
    FiniteGraph.Walk
      (fun X Y : MaximalIsotropic Q n => LinFlat.Adjacent X.1 Y.1) A B := by
  let Z : LinFlat (ZMod 2) V 0 := {
    carrier := ⊥
    finrank_eq := by simp
  }
  let Atop : LinFlat (ZMod 2) V (1 + (n - 1)) := {
    carrier := A.1.carrier
    finrank_eq := by rw [A.1.finrank_eq]; omega
  }
  obtain ⟨p, _hpZ, hpA⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
    (K := ZMod 2) (V := V) (r := 0) (k := 1) (d := n - 1)
    Z Atop bot_le (by omega)
  have hpA' : p.carrier ≤ A.1.carrier := by simpa [Atop] using hpA
  have hpIso : IsIsotropicSubmodule Q p.carrier :=
    isIsotropicSubmodule_mono A.2 hpA'
  have mapWalk : ∀ {X Y : MaximalIsotropicThroughPoint Q p n},
      FiniteGraph.Walk
        (fun U W : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent U.1 W.1) X Y →
      FiniteGraph.Walk
        (fun U W : MaximalIsotropic Q n => LinFlat.Adjacent U.1 W.1)
        (⟨X.1, X.2.1⟩ : MaximalIsotropic Q n)
        (⟨Y.1, Y.2.1⟩ : MaximalIsotropic Q n) := by
    intro X Y hwalk
    induction hwalk with
    | nil X => exact FiniteGraph.Walk.nil (⟨X.1, X.2.1⟩ : MaximalIsotropic Q n)
    | cons hXY rest ih =>
        rename_i U W Z
        exact @FiniteGraph.Walk.cons (MaximalIsotropic Q n)
          (fun M N => LinFlat.Adjacent M.1 N.1)
          ⟨U.1, U.2.1⟩ ⟨W.1, W.2.1⟩ ⟨Z.1, Z.2.1⟩ hXY ih
  obtain ⟨B', hB'iso, hpB', hB'eq | hB'adj⟩ :=
    exists_isotropic_adjacent_containing_point hV Q hQ B.1 B.2 p hpIso
  · subst B'
    let X : MaximalIsotropicThroughPoint Q p n := ⟨A.1, A.2, hpA'⟩
    let Y : MaximalIsotropicThroughPoint Q p n := ⟨B.1, B.2, hpB'⟩
    have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p X Y
    exact mapWalk hwalk
  · let X : MaximalIsotropicThroughPoint Q p n := ⟨A.1, A.2, hpA'⟩
    let Y : MaximalIsotropicThroughPoint Q p n := ⟨B', hB'iso, hpB'⟩
    have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p X Y
    have hmap := mapWalk hwalk
    have hB'adj' : LinFlat.Adjacent B' B.1 :=
      (LinFlat.adjacent_comm B.1 B').mp hB'adj
    have append_walk : ∀ {X Y Z : MaximalIsotropic Q n},
        FiniteGraph.Walk
          (fun U W : MaximalIsotropic Q n => LinFlat.Adjacent U.1 W.1) X Y →
        FiniteGraph.Walk
          (fun U W : MaximalIsotropic Q n => LinFlat.Adjacent U.1 W.1) Y Z →
        FiniteGraph.Walk
          (fun U W : MaximalIsotropic Q n => LinFlat.Adjacent U.1 W.1) X Z := by
      intro X Y Z h₁ h₂
      induction h₁ with
      | nil X => exact h₂
      | cons hXY rest ih => exact FiniteGraph.Walk.cons hXY (ih h₂)
    exact append_walk hmap
      (FiniteGraph.Walk.cons hB'adj' (FiniteGraph.Walk.nil B))

/-- If the same isotropic `k`-space lies in two maximal isotropic flats, the two restrictions of
`f` agree at the corresponding subflats (both equal the value of `f`).  This incidence statement
is the first overlap law in the proof of Lemma 5.4. -/
theorem maximal_restrictions_agree_on_common_subflat
    {n k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    (A B : LinFlat (ZMod 2) V n)
    (hA : IsIsotropicSubmodule Q A.carrier)
    (hB : IsIsotropicSubmodule Q B.carrier)
    (S : LinFlat (ZMod 2) V k)
    (hSA : S.carrier ≤ A.carrier)
    (hSB : S.carrier ≤ B.carrier)
    (f : IsotropicSpace Q k → ℝ) :
    restrictToMaximal A hA f
        ((LinFlat.belowEquivSubspace A (t := k)) ⟨S, hSA⟩) =
      restrictToMaximal B hB f
        ((LinFlat.belowEquivSubspace B (t := k)) ⟨S, hSB⟩) := by
  dsimp [restrictToMaximal, maximalFlatRestriction]
  apply congrArg f
  apply Subtype.ext
  apply LinFlat.ext
  let eA := LinFlat.belowEquivSubspace A (t := k)
  let eB := LinFlat.belowEquivSubspace B (t := k)
  change (eA.symm (eA ⟨S, hSA⟩)).1.carrier =
    (eB.symm (eB ⟨S, hSB⟩)).1.carrier
  have hAeq := eA.symm_apply_apply ⟨S, hSA⟩
  have hBeq := eB.symm_apply_apply ⟨S, hSB⟩
  rw [hAeq, hBeq]

/-- Two restrictions to maximal flats sharing an `(n - 1)`-flat cannot be opposite constants on
their common `k`-subflats.  This is the constant case of the propagation over maximal
flats. -/
theorem maximal_restrictions_not_opposite_constants
    [Fintype V] {n k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    (H : LinFlat (ZMod 2) V (n - 1))
    (A B : LinFlat (ZMod 2) V n)
    (hA : IsIsotropicSubmodule Q A.carrier)
    (hB : IsIsotropicSubmodule Q B.carrier)
    (hAH : H.carrier ≤ A.carrier)
    (hBH : H.carrier ≤ B.carrier)
    (f : IsotropicSpace Q k → ℝ)
    (hAone : restrictToMaximal A hA f = fun _ => 1)
    (hBzero : restrictToMaximal B hB f = fun _ => 0)
    (hk : 1 ≤ k) (hkn : 1 ≤ n - k) : False := by
  let Z : LinFlat (ZMod 2) V 0 := {
    carrier := ⊥
    finrank_eq := by simp
  }
  let H' : LinFlat (ZMod 2) V (k + ((n - 1) - k)) := {
    carrier := H.carrier
    finrank_eq := by rw [H.finrank_eq]; omega
  }
  obtain ⟨S, _hZS, hSH⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
    (K := ZMod 2) (V := V) Z H' bot_le (by omega)
  have hSA : S.carrier ≤ A.carrier := le_trans hSH hAH
  have hSB : S.carrier ≤ B.carrier := le_trans hSH hBH
  have hagree := maximal_restrictions_agree_on_common_subflat A B hA hB S hSA hSB f
  rw [hAone, hBzero] at hagree
  linarith

/-- Inside a flat `H` through a point `p`, there is a `k`-subflat (`k < dim H`) avoiding `p`.
This and the following lemmas are the incidence witnesses of the propagation over adjacent
maximal flats; they are stated in the ambient space. -/
lemma exists_subflat_below_avoiding_point [Fintype V] {h k : ℕ}
    (H : LinFlat (ZMod 2) V h) (p : LinFlat (ZMod 2) V 1)
    (hpH : p.carrier ≤ H.carrier) (hkh : k < h) :
    ∃ S : LinFlat (ZMod 2) V k, S.carrier ≤ H.carrier ∧
      ¬ p.carrier ≤ S.carrier := by
  let e₁ := LinFlat.belowEquivSubspace H (t := 1)
  let eₖ := LinFlat.belowEquivSubspace H (t := k)
  let pH : LinFlat (ZMod 2) H.carrier 1 := e₁ ⟨p, hpH⟩
  have hpHne : pH.carrier ≠ (⊥ : Submodule (ZMod 2) H.carrier) := by
    intro hbot
    have hfin := pH.finrank_eq
    rw [hbot, finrank_bot] at hfin
    omega
  obtain ⟨v, hvpH, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (p := pH.carrier) hpHne
  let Z : LinFlat (ZMod 2) H.carrier 0 := {
    carrier := ⊥
    finrank_eq := by simp
  }
  let vH : H.carrier := v
  have hvZ : vH ∉ Z.carrier := by
    intro hv
    have : v = 0 := by simpa [Z] using hv
    exact hv0 this
  obtain ⟨C, _hZC, hvC⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_superset_avoiding
    (K := ZMod 2) (V := H.carrier) (r := 0) (k := k) (n := h)
    H.finrank_eq Z vH hvZ (by simp) hkh
  let S : LinFlat (ZMod 2) V k := (eₖ.symm C).1
  have hSH : S.carrier ≤ H.carrier := (eₖ.symm C).2
  refine ⟨S, hSH, ?_⟩
  intro hpS
  have hInd := belowPointIndicator (A := H) C pH
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
  have hpback := e₁.symm_apply_apply ⟨p, hpH⟩
  have hpcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
    (congrArg Subtype.val hpback)
  rw [hpcar] at hInd
  change (if p.carrier ≤ S.carrier then 1 else 0) =
    (if pH.carrier ≤ C.carrier then 1 else 0) at hInd
  have hpHC : pH.carrier ≤ C.carrier := by
    by_contra hnot
    simp [hpS, hnot] at hInd
  exact hvC (hpHC hvpH)

lemma exists_subflat_below_contains_avoiding_point [Fintype V] {h k : ℕ}
    (H : LinFlat (ZMod 2) V h)
    (p q : LinFlat (ZMod 2) V 1)
    (hpH : p.carrier ≤ H.carrier) (hqH : q.carrier ≤ H.carrier)
    (hpq : p ≠ q) (hk : 1 ≤ k) (hkh : k < h) :
    ∃ S : LinFlat (ZMod 2) V k, S.carrier ≤ H.carrier ∧
      p.carrier ≤ S.carrier ∧ ¬ q.carrier ≤ S.carrier := by
  let e₁ := LinFlat.belowEquivSubspace H (t := 1)
  let eₖ := LinFlat.belowEquivSubspace H (t := k)
  let pH : LinFlat (ZMod 2) H.carrier 1 := e₁ ⟨p, hpH⟩
  let qH : LinFlat (ZMod 2) H.carrier 1 := e₁ ⟨q, hqH⟩
  have hpHqH : qH.carrier ≠ pH.carrier := by
    intro heq
    have hqpeq : qH = pH := LinFlat.ext heq
    have hsubeq : (⟨q, hqH⟩ : H.Below 1) = ⟨p, hpH⟩ := e₁.injective hqpeq
    have hcar : q.carrier = p.carrier :=
      congrArg (fun z : H.Below 1 => z.1.carrier) hsubeq
    exact hpq (LinFlat.ext hcar.symm)
  have hqnot : ¬ qH.carrier ≤ pH.carrier := by
    intro hle
    apply hpHqH
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [qH.finrank_eq, pH.finrank_eq]
  obtain ⟨vq, hvqH, hvqnot⟩ : ∃ vq : H.carrier,
      vq ∈ qH.carrier ∧ vq ∉ pH.carrier := by
    by_contra hnone
    apply hqnot
    intro v hv
    by_contra hvnot
    exact hnone ⟨v, hv, hvnot⟩
  obtain ⟨C, hpHC, hvqC⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_superset_avoiding
    (K := ZMod 2) (V := H.carrier) (r := 1) (k := k) (n := h)
    H.finrank_eq pH vq hvqnot hk hkh
  let S : LinFlat (ZMod 2) V k := (eₖ.symm C).1
  have hSH : S.carrier ≤ H.carrier := (eₖ.symm C).2
  refine ⟨S, hSH, ?_, ?_⟩
  · have hInd := belowPointIndicator (A := H) C pH
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
    have hpback := e₁.symm_apply_apply ⟨p, hpH⟩
    have hpcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpback)
    rw [hpcar] at hInd
    change (if p.carrier ≤ S.carrier then 1 else 0) =
      (if pH.carrier ≤ C.carrier then 1 else 0) at hInd
    simpa [hpHC] using hInd
  · intro hqS
    have hInd := belowPointIndicator (A := H) C qH
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
    have hqback := e₁.symm_apply_apply ⟨q, hqH⟩
    have hqcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hqback)
    rw [hqcar] at hInd
    change (if q.carrier ≤ S.carrier then 1 else 0) =
      (if qH.carrier ≤ C.carrier then 1 else 0) at hInd
    have hqHC : qH.carrier ≤ C.carrier := by
      by_contra hnot
      simp [hqS, hnot] at hInd
    exact hvqC (hqHC hvqH)

lemma exists_subflat_below_contains_point [Fintype V] {h k : ℕ}
    (H : LinFlat (ZMod 2) V h) (p : LinFlat (ZMod 2) V 1)
    (hpH : p.carrier ≤ H.carrier) (hk : 1 ≤ k) (hkh : k ≤ h) :
    ∃ S : LinFlat (ZMod 2) V k, S.carrier ≤ H.carrier ∧
      p.carrier ≤ S.carrier := by
  let e₁ := LinFlat.belowEquivSubspace H (t := 1)
  let eₖ := LinFlat.belowEquivSubspace H (t := k)
  let pH : LinFlat (ZMod 2) H.carrier 1 := e₁ ⟨p, hpH⟩
  let Top : LinFlat (ZMod 2) H.carrier (k + (h - k)) := {
    carrier := ⊤
    finrank_eq := by
      rw [finrank_top, H.finrank_eq]
      omega
  }
  obtain ⟨C, hpC, _hCTop⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
    (K := ZMod 2) (V := H.carrier) (r := 1) (k := k) (d := h - k)
    pH Top le_top hk
  let S : LinFlat (ZMod 2) V k := (eₖ.symm C).1
  have hSH : S.carrier ≤ H.carrier := (eₖ.symm C).2
  refine ⟨S, hSH, ?_⟩
  have hInd := belowPointIndicator (A := H) C pH
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
  have hpback := e₁.symm_apply_apply ⟨p, hpH⟩
  have hpcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
    (congrArg Subtype.val hpback)
  rw [hpcar] at hInd
  change (if p.carrier ≤ S.carrier then 1 else 0) =
    (if pH.carrier ≤ C.carrier then 1 else 0) at hInd
  simpa [hpC] using hInd

lemma exists_subflat_below_outside_hyperplane_of_codim_one [Fintype V] {h k : ℕ}
    (H : LinFlat (ZMod 2) V h)
    (π : LinFlat (ZMod 2) V (h - 1))
    (hk : 1 ≤ k) (hkh : k ≤ h - 1) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      ¬R.carrier ≤ π.carrier := by
  obtain ⟨x, hxH, hxπ⟩ : ∃ x : V, x ∈ H.carrier ∧ x ∉ π.carrier := by
    by_contra hnone
    have hHπ : H.carrier ≤ π.carrier := by
      intro x hx
      by_contra hx'
      exact hnone ⟨x, hx, hx'⟩
    have hfin := Submodule.finrank_mono hHπ
    rw [H.finrank_eq, π.finrank_eq] at hfin
    omega
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply hxπ
    rw [hxzero]
    exact π.carrier.zero_mem
  let p : LinFlat (ZMod 2) V 1 := {
    carrier := Submodule.span (ZMod 2) ({x} : Set V)
    finrank_eq := by rw [finrank_span_singleton hx0]
  }
  have hpH : p.carrier ≤ H.carrier :=
    (Submodule.span_singleton_le_iff_mem x H.carrier).2 hxH
  obtain ⟨R, hRH, hpR⟩ := exists_subflat_below_contains_point H p hpH hk (by omega)
  refine ⟨R, hRH, ?_⟩
  intro hRπ
  apply hxπ
  exact hRπ (hpR (Submodule.subset_span (Set.mem_singleton x)))

lemma exists_subflat_below_contains_two_points [Fintype V] {h k : ℕ}
    (H : LinFlat (ZMod 2) V h)
    (p q : LinFlat (ZMod 2) V 1)
    (hpH : p.carrier ≤ H.carrier) (hqH : q.carrier ≤ H.carrier)
    (hpq : p ≠ q) (hk : 2 ≤ k) (hkh : k ≤ h) :
    ∃ S : LinFlat (ZMod 2) V k, S.carrier ≤ H.carrier ∧
      p.carrier ≤ S.carrier ∧ q.carrier ≤ S.carrier := by
  let e₁ := LinFlat.belowEquivSubspace H (t := 1)
  let eₖ := LinFlat.belowEquivSubspace H (t := k)
  let pH : LinFlat (ZMod 2) H.carrier 1 := e₁ ⟨p, hpH⟩
  let qH : LinFlat (ZMod 2) H.carrier 1 := e₁ ⟨q, hqH⟩
  have hpHqH : pH ≠ qH := by
    intro heq
    have hsubeq : (⟨p, hpH⟩ : H.Below 1) = ⟨q, hqH⟩ := e₁.injective heq
    have hcar : p.carrier = q.carrier :=
      congrArg (fun z : H.Below 1 => z.1.carrier) hsubeq
    exact hpq (LinFlat.ext hcar)
  let U : LinFlat (ZMod 2) H.carrier 2 := {
    carrier := pH.carrier ⊔ qH.carrier
    finrank_eq := by
      have hinter : pH.carrier ⊓ qH.carrier = ⊥ := by
        rw [inf_comm]
        exact Grassmann.DegreeOne.GrassmannGraph.pointCarrier_inf_eq_bot_of_ne (fun h => hpHqH h.symm)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq pH.carrier qH.carrier
      rw [hinter, finrank_bot, pH.finrank_eq, qH.finrank_eq] at hsum
      omega
  }
  let Top : LinFlat (ZMod 2) H.carrier (k + (h - k)) := {
    carrier := ⊤
    finrank_eq := by
      rw [finrank_top, H.finrank_eq]
      omega
  }
  obtain ⟨C, hpqC, _hCTop⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
    (K := ZMod 2) (V := H.carrier) (r := 2) (k := k) (d := h - k)
    U Top le_top hk
  let S : LinFlat (ZMod 2) V k := (eₖ.symm C).1
  have hSH : S.carrier ≤ H.carrier := (eₖ.symm C).2
  refine ⟨S, hSH, ?_, ?_⟩
  · have hInd := belowPointIndicator (A := H) C pH
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
    have hpback := e₁.symm_apply_apply ⟨p, hpH⟩
    have hpcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpback)
    rw [hpcar] at hInd
    change (if p.carrier ≤ S.carrier then 1 else 0) =
      (if pH.carrier ≤ C.carrier then 1 else 0) at hInd
    have hpUC : pH.carrier ≤ C.carrier := le_sup_left.trans hpqC
    simpa [hpUC] using hInd
  · have hInd := belowPointIndicator (A := H) C qH
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
    have hqback := e₁.symm_apply_apply ⟨q, hqH⟩
    have hqcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hqback)
    rw [hqcar] at hInd
    change (if q.carrier ≤ S.carrier then 1 else 0) =
      (if qH.carrier ≤ C.carrier then 1 else 0) at hInd
    have hqUC : qH.carrier ≤ C.carrier := le_sup_right.trans hpqC
    simpa [hqUC] using hInd

/-- Two distinct codimension-one subflats of `H` can both be avoided by a `k`-subflat of `H`.
The witness starts from the line spanned by the sum of one vector from each of the two
differences; over `𝔽₂` this sum lies outside both hyperplanes. -/
lemma exists_subflat_below_outside_two_hyperplanes [Fintype V] {h k : ℕ}
    (H : LinFlat (ZMod 2) V h)
    (π ρ : LinFlat (ZMod 2) V (h - 1))
    (hπH : π.carrier ≤ H.carrier) (hρH : ρ.carrier ≤ H.carrier)
    (hne : π.carrier ≠ ρ.carrier)
    (hk : 1 ≤ k) (hkh : k ≤ h - 1) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      ¬R.carrier ≤ π.carrier ∧ ¬R.carrier ≤ ρ.carrier := by
  have hπnotρ : ¬π.carrier ≤ ρ.carrier := by
    intro hπρ
    apply hne
    apply Submodule.eq_of_le_of_finrank_eq hπρ
    rw [π.finrank_eq, ρ.finrank_eq]
  have hρnotπ : ¬ρ.carrier ≤ π.carrier := by
    intro hρπ
    apply hne
    symm
    apply Submodule.eq_of_le_of_finrank_eq hρπ
    rw [ρ.finrank_eq, π.finrank_eq]
  have hx : ∃ x : V, x ∈ π.carrier ∧ x ∉ ρ.carrier := by
    by_contra hnone
    apply hπnotρ
    intro x hx
    by_contra hxr
    exact hnone ⟨x, hx, hxr⟩
  have hy : ∃ y : V, y ∈ ρ.carrier ∧ y ∉ π.carrier := by
    by_contra hnone
    apply hρnotπ
    intro y hy
    by_contra hyp
    exact hnone ⟨y, hy, hyp⟩
  rcases hx with ⟨x, hxp, hxr⟩
  rcases hy with ⟨y, hyr, hyp⟩
  let z : V := x + y
  have hzH : z ∈ H.carrier := by
    exact H.carrier.add_mem (hπH hxp) (hρH hyr)
  have hzp : z ∉ π.carrier := by
    intro hzp
    apply hyp
    have hsub : y = z - x := by
      dsimp [z]
      abel
    rw [hsub]
    exact π.carrier.sub_mem hzp hxp
  have hzr : z ∉ ρ.carrier := by
    intro hzr
    apply hxr
    have hsub : x = z - y := by
      dsimp [z]
      abel
    rw [hsub]
    exact ρ.carrier.sub_mem hzr hyr
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzp
    rw [hz]
    exact π.carrier.zero_mem
  let pz : LinFlat (ZMod 2) V 1 := {
    carrier := Submodule.span (ZMod 2) ({z} : Set V)
    finrank_eq := by rw [finrank_span_singleton hz0]
  }
  have hpzH : pz.carrier ≤ H.carrier :=
    (Submodule.span_singleton_le_iff_mem z H.carrier).2 hzH
  obtain ⟨R, hRH, hpzR⟩ :=
    exists_subflat_below_contains_point H pz hpzH hk (by omega)
  refine ⟨R, hRH, ?_, ?_⟩
  · intro hRπ
    apply hzp
    exact hRπ (hpzR (Submodule.subset_span (Set.mem_singleton z)))
  · intro hRρ
    apply hzr
    exact hRρ (hpzR (Submodule.subset_span (Set.mem_singleton z)))

/-- Two proper submodules cannot cover `H`: some vector of `H` lies outside both.  Over `𝔽₂`,
when the first two candidates fall in opposite submodules, their sum works. -/
lemma exists_vector_below_outside_two [Fintype V] {h : ℕ}
    (H : LinFlat (ZMod 2) V h)
    (U W : Submodule (ZMod 2) V)
    (hUproper : ¬H.carrier ≤ U) (hWproper : ¬H.carrier ≤ W) :
    ∃ z : V, z ∈ H.carrier ∧ z ∉ U ∧ z ∉ W := by
  have hx : ∃ x : V, x ∈ H.carrier ∧ x ∉ U := by
    by_contra hnone
    apply hUproper
    intro x hx
    by_contra hxu
    exact hnone ⟨x, hx, hxu⟩
  have hy : ∃ y : V, y ∈ H.carrier ∧ y ∉ W := by
    by_contra hnone
    apply hWproper
    intro y hy
    by_contra hyw
    exact hnone ⟨y, hy, hyw⟩
  rcases hx with ⟨x, hxH, hxU⟩
  rcases hy with ⟨y, hyH, hyW⟩
  by_cases hxW : x ∉ W
  · exact ⟨x, hxH, hxU, hxW⟩
  by_cases hyU : y ∉ U
  · exact ⟨y, hyH, hyU, hyW⟩
  refine ⟨x + y, H.carrier.add_mem hxH hyH, ?_, ?_⟩
  · intro hxyU
    apply hxU
    have hyU' : y ∈ U := not_not.mp hyU
    have hsub : x = (x + y) - y := by abel
    rw [hsub]
    exact U.sub_mem hxyU hyU'
  · intro hxyW
    apply hyW
    have hxW' : x ∈ W := not_not.mp hxW
    have hsub : y = (x + y) - x := by abel
    rw [hsub]
    exact W.sub_mem hxyW hxW'

/-- A `k`-subflat of `H` can avoid a point and two hyperplanes of `H` at once.  When the first
vector outside both hyperplanes lies on the point, adding a nonzero vector of their intersection
moves it off the point while keeping it outside both. -/
lemma exists_subflat_below_avoiding_point_and_two_hyperplanes [Fintype V] {h k : ℕ}
    (H : LinFlat (ZMod 2) V h)
    (p : LinFlat (ZMod 2) V 1)
    (π ρ : LinFlat (ZMod 2) V (h - 1))
    (hpH : p.carrier ≤ H.carrier)
    (hπH : π.carrier ≤ H.carrier) (hρH : ρ.carrier ≤ H.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hh : 3 ≤ h) (hk : 1 ≤ k) (hkh : k < h) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      ¬p.carrier ≤ R.carrier ∧ ¬R.carrier ≤ π.carrier ∧
      ¬R.carrier ≤ ρ.carrier := by
  have hHπ : ¬H.carrier ≤ π.carrier := by
    intro hHπ
    have hdim := Submodule.finrank_mono hHπ
    rw [H.finrank_eq, π.finrank_eq] at hdim
    omega
  have hHρ : ¬H.carrier ≤ ρ.carrier := by
    intro hHρ
    have hdim := Submodule.finrank_mono hHρ
    rw [H.finrank_eq, ρ.finrank_eq] at hdim
    omega
  obtain ⟨z, hzH, hzπ, hzρ⟩ :=
    exists_vector_below_outside_two H π.carrier ρ.carrier hHπ hHρ
  have hIpos : 1 ≤ Module.finrank (ZMod 2)
      (π.carrier ⊓ ρ.carrier : Submodule (ZMod 2) V) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq π.carrier ρ.carrier
    have hsup : Module.finrank (ZMod 2)
        (π.carrier ⊔ ρ.carrier : Submodule (ZMod 2) V) ≤ h :=
      by simpa [H.finrank_eq] using Submodule.finrank_mono (sup_le hπH hρH)
    rw [π.finrank_eq, ρ.finrank_eq] at hsum
    omega
  have hIne : (π.carrier ⊓ ρ.carrier : Submodule (ZMod 2) V) ≠ ⊥ := by
    intro hI
    have hIfin := hIpos
    rw [hI, finrank_bot] at hIfin
    omega
  obtain ⟨w, hwI, hw0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (p := π.carrier ⊓ ρ.carrier) hIne
  have hwπ : w ∈ π.carrier :=
    (inf_le_left : π.carrier ⊓ ρ.carrier ≤ π.carrier) hwI
  have hwρ : w ∈ ρ.carrier :=
    (inf_le_right : π.carrier ⊓ ρ.carrier ≤ ρ.carrier) hwI
  have hwp : w ∉ p.carrier := by
    intro hwp
    have hpw : p.carrier = Submodule.span (ZMod 2) ({w} : Set V) := by
      have hEq : Submodule.span (ZMod 2) ({w} : Set V) = p.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem w p.carrier).2 hwp)
        rw [finrank_span_singleton hw0, p.finrank_eq]
      exact hEq.symm
    apply hpπ
    rw [hpw]
    exact (Submodule.span_singleton_le_iff_mem w π.carrier).2 hwπ
  by_cases hzp : z ∉ p.carrier
  · have hz0 : z ≠ 0 := by
      intro hz
      apply hzπ
      rw [hz]
      exact π.carrier.zero_mem
    let r : LinFlat (ZMod 2) V 1 := {
      carrier := Submodule.span (ZMod 2) ({z} : Set V)
      finrank_eq := by rw [finrank_span_singleton hz0]
    }
    have hrH : r.carrier ≤ H.carrier :=
      (Submodule.span_singleton_le_iff_mem z H.carrier).2 hzH
    have hrp : r ≠ p := by
      intro hrp
      apply hzp
      have hz_r : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
      rw [hrp] at hz_r
      exact hz_r
    obtain ⟨R, hRH, hrR, hpR⟩ :=
      exists_subflat_below_contains_avoiding_point H r p hrH hpH hrp hk hkh
    refine ⟨R, hRH, hpR, ?_, ?_⟩
    · intro hRπ
      apply hzπ
      exact hRπ (hrR (Submodule.subset_span (Set.mem_singleton z)))
    · intro hRρ
      apply hzρ
      exact hRρ (hrR (Submodule.subset_span (Set.mem_singleton z)))
  · have hzp' : z ∈ p.carrier := not_not.mp hzp
    let z' : V := z + w
    have hwH : w ∈ H.carrier := hπH hwπ
    have hz'H : z' ∈ H.carrier := by
      exact H.carrier.add_mem hzH hwH
    have hz'π : z' ∉ π.carrier := by
      intro hz'π
      apply hzπ
      have hz_eq : z = z' - w := by
        dsimp [z']
        abel
      rw [hz_eq]
      exact π.carrier.sub_mem hz'π hwπ
    have hz'ρ : z' ∉ ρ.carrier := by
      intro hz'ρ
      apply hzρ
      have hz_eq : z = z' - w := by
        dsimp [z']
        abel
      rw [hz_eq]
      exact ρ.carrier.sub_mem hz'ρ hwρ
    have hz'p : z' ∉ p.carrier := by
      intro hz'p
      apply hwp
      have hw_eq : w = z' - z := by
        dsimp [z']
        abel
      rw [hw_eq]
      exact p.carrier.sub_mem hz'p hzp'
    have hz'0 : z' ≠ 0 := by
      intro hz'
      apply hz'π
      rw [hz']
      exact π.carrier.zero_mem
    let r : LinFlat (ZMod 2) V 1 := {
      carrier := Submodule.span (ZMod 2) ({z'} : Set V)
      finrank_eq := by rw [finrank_span_singleton hz'0]
    }
    have hrH : r.carrier ≤ H.carrier :=
      (Submodule.span_singleton_le_iff_mem z' H.carrier).2 hz'H
    have hrp : r ≠ p := by
      intro hrp
      apply hz'p
      have hz'_r : z' ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z')
      rw [hrp] at hz'_r
      exact hz'_r
    obtain ⟨R, hRH, hrR, hpR⟩ :=
      exists_subflat_below_contains_avoiding_point H r p hrH hpH hrp hk hkh
    refine ⟨R, hRH, hpR, ?_, ?_⟩
    · intro hRπ
      apply hz'π
      exact hRπ (hrR (Submodule.subset_span (Set.mem_singleton z')))
    · intro hRρ
      apply hz'ρ
      exact hRρ (hrR (Submodule.subset_span (Set.mem_singleton z')))

/-- For `f = p⁺ ∨ π⁺` on an `(n - 1)`-flat `H`, there is a common `k`-flat on which both the point
and the hyperplane condition fail.  This is the witness used when an adjacent hyperplane
contains all of `H`. -/
lemma exists_subflat_below_mixed_zero [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (p : LinFlat (ZMod 2) V 1)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hpH : p.carrier ≤ H.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      ¬p.carrier ≤ R.carrier ∧ ¬R.carrier ≤ π.carrier := by
  have hHp : ¬H.carrier ≤ p.carrier := by
    intro hHp
    have hdim := Submodule.finrank_mono hHp
    rw [H.finrank_eq, p.finrank_eq] at hdim
    omega
  have hHπ : ¬H.carrier ≤ π.carrier := by
    intro hHπ
    have hdim := Submodule.finrank_mono hHπ
    rw [H.finrank_eq, π.finrank_eq] at hdim
    omega
  obtain ⟨z, hzH, hzp, hzπ⟩ :=
    exists_vector_below_outside_two H p.carrier π.carrier hHp hHπ
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzp
    rw [hz]
    exact p.carrier.zero_mem
  let r : LinFlat (ZMod 2) V 1 := {
    carrier := Submodule.span (ZMod 2) ({z} : Set V)
    finrank_eq := by rw [finrank_span_singleton hz0]
  }
  have hrH : r.carrier ≤ H.carrier :=
    (Submodule.span_singleton_le_iff_mem z H.carrier).2 hzH
  have hrp : r ≠ p := by
    intro hrp
    apply hzp
    have hz_r : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
    rw [hrp] at hz_r
    exact hz_r
  obtain ⟨R, hRH, hrR, hpR⟩ :=
    exists_subflat_below_contains_avoiding_point H r p hrH
      hpH hrp (show 1 ≤ k from by omega) (by
        have hk_le_n : k ≤ n := by
          by_contra h
          have hnk : n ≤ k := Nat.le_of_not_ge h
          have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
          omega
        have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
        apply Nat.lt_sub_iff_add_lt.mpr
        omega)
  refine ⟨R, hRH, hpR, ?_⟩
  intro hRπ
  apply hzπ
  exact hRπ (hrR (Submodule.subset_span (Set.mem_singleton z)))

/-- Two distinct sections of the form `p⁺ ∨ π⁺` disagree on an explicit common `k`-flat.  The
witness first avoids the rank-two span of the two points, then extends a line through the
source point while avoiding a nonzero vector of the target point. -/
lemma exists_subflat_below_mixed_positive_witness [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (p q : LinFlat (ZMod 2) V 1)
    (hpH : p.carrier ≤ H.carrier) (hqH : q.carrier ≤ H.carrier)
    (hpq : p ≠ q)
    (τ : LinFlat (ZMod 2) V (n - 1))
    (hHτ : ¬H.carrier ≤ τ.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      p.carrier ≤ R.carrier ∧ ¬q.carrier ≤ R.carrier ∧
      ¬R.carrier ≤ τ.carrier := by
  let U : LinFlat (ZMod 2) V 2 := {
    carrier := p.carrier ⊔ q.carrier
    finrank_eq := by
      have hinter : p.carrier ⊓ q.carrier = (⊥ : Submodule (ZMod 2) V) :=
        Grassmann.DegreeOne.GrassmannGraph.pointCarrier_inf_eq_bot_of_ne hpq
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.carrier q.carrier
      rw [hinter, finrank_bot, p.finrank_eq, q.finrank_eq] at hsum
      omega
  }
  have hUproper : ¬H.carrier ≤ U.carrier := by
    intro hHU
    have hdim := Submodule.finrank_mono hHU
    rw [H.finrank_eq, U.finrank_eq] at hdim
    omega
  let I : Submodule (ZMod 2) V := H.carrier ⊓ τ.carrier
  have hIproper : ¬H.carrier ≤ I := by
    intro hHI
    apply hHτ
    exact le_trans hHI inf_le_right
  obtain ⟨z, hzH, hzU, hzI⟩ :=
    exists_vector_below_outside_two H U.carrier I hUproper hIproper
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzU
    rw [hz]
    exact U.carrier.zero_mem
  let r : LinFlat (ZMod 2) V 1 := {
    carrier := Submodule.span (ZMod 2) ({z} : Set V)
    finrank_eq := by rw [finrank_span_singleton hz0]
  }
  have hrH : r.carrier ≤ H.carrier :=
    (Submodule.span_singleton_le_iff_mem z H.carrier).2 hzH
  have hrp : r ≠ p := by
    intro hrp
    apply hzU
    have hz_r : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
    rw [hrp] at hz_r
    exact (show p.carrier ≤ U.carrier from le_sup_left) hz_r
  let U₀ : LinFlat (ZMod 2) V 2 := {
    carrier := p.carrier ⊔ r.carrier
    finrank_eq := by
      have hinter : p.carrier ⊓ r.carrier = (⊥ : Submodule (ZMod 2) V) :=
        Grassmann.DegreeOne.GrassmannGraph.pointCarrier_inf_eq_bot_of_ne (Ne.symm hrp)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.carrier r.carrier
      rw [hinter, finrank_bot, p.finrank_eq, r.finrank_eq] at hsum
      omega
  }
  have hU₀H : U₀.carrier ≤ H.carrier := sup_le hpH hrH
  have hqU₀ : ¬q.carrier ≤ U₀.carrier := by
    intro hqU₀
    have hUle : U.carrier ≤ U₀.carrier := sup_le le_sup_left hqU₀
    have hEq : U.carrier = U₀.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hUle
      rw [U.finrank_eq, U₀.finrank_eq]
    have hzU₀ : z ∈ U₀.carrier :=
      (show r.carrier ≤ U₀.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton z))
    exact hzU (hEq.symm ▸ hzU₀)
  have hqnebot : q.carrier ≠ (⊥ : Submodule (ZMod 2) V) := by
    intro hqbot
    have hdim := q.finrank_eq
    rw [hqbot, finrank_bot] at hdim
    omega
  obtain ⟨v, hvq, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (p := q.carrier) hqnebot
  have hqspan : q.carrier = Submodule.span (ZMod 2) ({v} : Set V) := by
    have hEq : Submodule.span (ZMod 2) ({v} : Set V) = q.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v q.carrier).2 hvq)
      rw [finrank_span_singleton hv0, q.finrank_eq]
    exact hEq.symm
  have hvU₀ : v ∉ U₀.carrier := by
    intro hvU₀
    apply hqU₀
    rw [hqspan]
    exact (Submodule.span_singleton_le_iff_mem v U₀.carrier).2 hvU₀
  obtain ⟨R, hU₀R, hRH, hvR⟩ :=
    Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_avoiding_vector (r := 2) (k := k) (s := n - 1)
      H U₀ hU₀H v (hqH hvq) hvU₀ hk (by omega)
  refine ⟨R, hRH, le_trans le_sup_left hU₀R, ?_, ?_⟩
  · intro hqR
    exact hvR (hqR hvq)
  · intro hRτ
    apply hzI
    have hzR : z ∈ R.carrier :=
      hU₀R ((show r.carrier ≤ U₀.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton z)))
    exact (le_inf hRH hRτ) hzR

/-- A point `p ≤ H` lies in a `k`-subflat of `H` that is not contained in a given adjacent
hyperplane. -/
lemma exists_subflat_below_contains_point_outside_hyperplane [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (τ : LinFlat (ZMod 2) V (n - 1)) (hHτ : ¬H.carrier ≤ τ.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      p.carrier ≤ R.carrier ∧ ¬R.carrier ≤ τ.carrier := by
  obtain ⟨z, hzH, hzτ⟩ : ∃ z : V, z ∈ H.carrier ∧ z ∉ τ.carrier := by
    by_contra hnone
    apply hHτ
    intro z hzH
    by_contra hzτ
    exact hnone ⟨z, hzH, hzτ⟩
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzτ
    rw [hz]
    exact τ.carrier.zero_mem
  let r : LinFlat (ZMod 2) V 1 := {
    carrier := Submodule.span (ZMod 2) ({z} : Set V)
    finrank_eq := by rw [finrank_span_singleton hz0]
  }
  have hrH : r.carrier ≤ H.carrier :=
    (Submodule.span_singleton_le_iff_mem z H.carrier).2 hzH
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
  by_cases hrp : r = p
  · obtain ⟨R, hRH, hpR⟩ :=
      exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
    have hzR : z ∈ R.carrier := by
      have hz_r : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
      rw [hrp] at hz_r
      exact hpR hz_r
    have hRτ : ¬R.carrier ≤ τ.carrier := by
      intro hRτ
      exact hzτ (hRτ hzR)
    exact ⟨R, hRH, hpR, hRτ⟩
  · obtain ⟨R, hRH, hpR, hrR⟩ :=
      exists_subflat_below_contains_two_points H p r hpH hrH
        (Ne.symm hrp) hk hk_le_h
    have hzR : z ∈ R.carrier := hrR (Submodule.subset_span (Set.mem_singleton z))
    have hRτ : ¬R.carrier ≤ τ.carrier := by
      intro hRτ
      exact hzτ (hRτ hzR)
    exact ⟨R, hRH, hpR, hRτ⟩

/-- A `k`-subflat of `H` can avoid the point `p ≤ H` while not being contained in a given
adjacent hyperplane.  The proof chooses a vector outside both the point and the hyperplane and
extends its line while avoiding `p`. -/
lemma exists_subflat_below_avoiding_point_outside_hyperplane [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (τ : LinFlat (ZMod 2) V (n - 1)) (hHτ : ¬H.carrier ≤ τ.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      ¬p.carrier ≤ R.carrier ∧ ¬R.carrier ≤ τ.carrier := by
  have hHp : ¬H.carrier ≤ p.carrier := by
    intro hHp
    have hdim := Submodule.finrank_mono hHp
    rw [H.finrank_eq, p.finrank_eq] at hdim
    omega
  obtain ⟨z, hzH, hzp, hzτ⟩ :=
    exists_vector_below_outside_two H p.carrier τ.carrier hHp hHτ
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzp
    rw [hz]
    exact p.carrier.zero_mem
  let r : LinFlat (ZMod 2) V 1 := {
    carrier := Submodule.span (ZMod 2) ({z} : Set V)
    finrank_eq := by rw [finrank_span_singleton hz0]
  }
  have hrH : r.carrier ≤ H.carrier :=
    (Submodule.span_singleton_le_iff_mem z H.carrier).2 hzH
  have hrp : r ≠ p := by
    intro hrp
    apply hzp
    have hz_r : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
    rw [hrp] at hz_r
    exact hz_r
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk' : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk'
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  obtain ⟨R, hRH, hrR, hpR⟩ :=
    exists_subflat_below_contains_avoiding_point H r p hrH hpH hrp (by omega) hk_lt_h
  refine ⟨R, hRH, hpR, ?_⟩
  intro hRτ
  apply hzτ
  exact hRτ (hrR (Submodule.subset_span (Set.mem_singleton z)))

/-- Two distinct hyperplanes of an `n`-flat meet in an `(n - 2)`-flat.  This is the intersection
used by the point and `p⁺ ∨ π⁺` overlap witnesses below. -/
lemma exists_adjacent_hyperplane_intersection [Fintype V] {n : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (τ : LinFlat (ZMod 2) V (n - 1))
    (hBH : H.carrier ≤ B.carrier) (hτB : τ.carrier ≤ B.carrier)
    (hHτ : ¬H.carrier ≤ τ.carrier) :
    ∃ ρ : LinFlat (ZMod 2) V (n - 2),
      ρ.carrier = H.carrier ⊓ τ.carrier := by
  have hsup : H.carrier ⊔ τ.carrier = B.carrier := by
    apply le_antisymm
    · exact sup_le hBH hτB
    · have hmono : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) ≤
          Module.finrank (ZMod 2) B.carrier :=
        Submodule.finrank_mono (sup_le hBH hτB)
      have hlefin : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) ≤ n := by
        simpa [B.finrank_eq] using hmono
      have hmonoH : Module.finrank (ZMod 2) H.carrier ≤
          Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) :=
        Submodule.finrank_mono le_sup_left
      have hgefin : n - 1 ≤ Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) := by
        simpa [H.finrank_eq] using hmonoH
      have hcases : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) = n - 1 ∨
          Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) = n := by
        omega
      rcases hcases with hcase | hcase
      · have hHeq : H.carrier = H.carrier ⊔ τ.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_left
          rw [H.finrank_eq, hcase]
        have htH : τ.carrier ≤ H.carrier := by
          calc
            τ.carrier ≤ H.carrier ⊔ τ.carrier := le_sup_right
            _ = H.carrier := hHeq.symm
        have htHeq : τ.carrier = H.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq htH
          rw [τ.finrank_eq, H.finrank_eq]
        exact False.elim (hHτ (by simp [htHeq]))
      · have hEq : H.carrier ⊔ τ.carrier = B.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq (sup_le hBH hτB)
          rw [hcase, B.finrank_eq]
        exact hEq.symm ▸ le_rfl
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H.carrier τ.carrier
  have hsupfin : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) =
      Module.finrank (ZMod 2) B.carrier :=
    congrArg (fun S : Submodule (ZMod 2) V => Module.finrank (ZMod 2) S) hsup
  rw [hsupfin] at hsum
  have hsumB : Module.finrank (ZMod 2) B.carrier +
        Module.finrank (ZMod 2) (H.carrier ⊓ τ.carrier : Submodule (ZMod 2) V) =
      Module.finrank (ZMod 2) H.carrier + Module.finrank (ZMod 2) τ.carrier := by
    simpa using hsum
  rw [B.finrank_eq, H.finrank_eq, τ.finrank_eq] at hsumB
  have hIfin : Module.finrank (ZMod 2)
      (H.carrier ⊓ τ.carrier : Submodule (ZMod 2) V) = n - 2 := by
    omega
  exact ⟨{ carrier := H.carrier ⊓ τ.carrier, finrank_eq := hIfin }, rfl⟩

/-- When the target hyperplane does not contain `H`, the witness of
`exists_subflat_below_mixed_zero` can also be chosen outside the target hyperplane.  Its
intersection with `H` has codimension two, so
`exists_subflat_below_avoiding_point_and_two_hyperplanes` applies. -/
lemma exists_subflat_below_mixed_zero_outside_hyperplane [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n) (hBH : H.carrier ≤ B.carrier)
    (τ : LinFlat (ZMod 2) V (n - 1)) (hτB : τ.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2)) (hπH : π.carrier ≤ H.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hHτ : ¬H.carrier ≤ τ.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k) :
    ∃ R : LinFlat (ZMod 2) V k, R.carrier ≤ H.carrier ∧
      ¬p.carrier ≤ R.carrier ∧ ¬R.carrier ≤ π.carrier ∧
      ¬R.carrier ≤ τ.carrier := by
  let I : Submodule (ZMod 2) V := H.carrier ⊓ τ.carrier
  have hsup : H.carrier ⊔ τ.carrier = B.carrier := by
    apply le_antisymm
    · exact sup_le hBH hτB
    · have hmono : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) ≤
          Module.finrank (ZMod 2) B.carrier :=
        Submodule.finrank_mono (sup_le hBH hτB)
      have hlefin : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) ≤ n := by
        simpa [B.finrank_eq] using hmono
      have hmonoH : Module.finrank (ZMod 2) H.carrier ≤
          Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) :=
        Submodule.finrank_mono le_sup_left
      have hgefin : n - 1 ≤ Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) := by
        simpa [H.finrank_eq] using hmonoH
      have hcases : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) = n - 1 ∨
          Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) = n := by
        omega
      rcases hcases with hcase | hcase
      · have hHeq : H.carrier = H.carrier ⊔ τ.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_left
          rw [H.finrank_eq, hcase]
        have htH : τ.carrier ≤ H.carrier := by
          calc
            τ.carrier ≤ H.carrier ⊔ τ.carrier := le_sup_right
            _ = H.carrier := hHeq.symm
        have htHeq : τ.carrier = H.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq htH
          rw [τ.finrank_eq, H.finrank_eq]
        exact False.elim (hHτ (by simp [htHeq]))
      · have hEq : H.carrier ⊔ τ.carrier = B.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq (sup_le hBH hτB)
          rw [hcase, B.finrank_eq]
        exact hEq.symm ▸ le_rfl
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H.carrier τ.carrier
  have hsupfin : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ.carrier) =
      Module.finrank (ZMod 2) B.carrier :=
    congrArg (fun S : Submodule (ZMod 2) V => Module.finrank (ZMod 2) S) hsup
  rw [hsupfin] at hsum
  have hsumB : Module.finrank (ZMod 2) B.carrier + Module.finrank (ZMod 2) ↥I =
      Module.finrank (ZMod 2) H.carrier + Module.finrank (ZMod 2) τ.carrier := by
    simpa [I] using hsum
  rw [B.finrank_eq, H.finrank_eq, τ.finrank_eq] at hsumB
  have hIfin : Module.finrank (ZMod 2) I = n - 2 := by omega
  let ρ : LinFlat (ZMod 2) V (n - 2) := {
    carrier := I
    finrank_eq := hIfin
  }
  have hρH : ρ.carrier ≤ H.carrier := inf_le_left
  obtain ⟨R, hRH, hpR, hRπ, hRρ⟩ :=
    exists_subflat_below_avoiding_point_and_two_hyperplanes H p π ρ
      hpH hπH hρH hpπ (by
        have hk_le_n : k ≤ n := by
          by_contra h
          have hnk' : n ≤ k := Nat.le_of_not_ge h
          have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk'
          omega
        have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
        apply Nat.le_sub_of_add_le
        omega) (show 1 ≤ k from by omega) (by
        have hk_le_n : k ≤ n := by
          by_contra h
          have hnk' : n ≤ k := Nat.le_of_not_ge h
          have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk'
          omega
        have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
        apply Nat.lt_sub_iff_add_lt.mpr
        omega)
  have hRτ : ¬R.carrier ≤ τ.carrier := by
    intro hRτ
    apply hRρ
    change R.carrier ≤ H.carrier ⊓ τ.carrier
    exact le_inf hRH hRτ
  exact ⟨R, hRH, hpR, hRπ, hRτ⟩

/-- Propagation of `p⁺ ∨ π⁺` to a target of the same form across adjacent maximal flats (part (b)
of Lemma 5.4): the common section fixes the point.  A different target point is separated by
`exists_subflat_below_mixed_positive_witness`, and a target hyperplane containing `H` by the
witness of `exists_subflat_below_mixed_zero`. -/
theorem adjacent_mixed_positive_overlap [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ q : LinFlat (ZMod 2) B.carrier 1,
      ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
        ¬q.carrier ≤ τ.carrier ∧
        g = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) :
    ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace B (t := 1))
        (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)).carrier ≤ τ.carrier ∧
      g = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
        ((LinFlat.belowEquivSubspace B (t := 1))
          (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)) τ := by
  let e₁ := LinFlat.belowEquivSubspace B (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
  let pB : LinFlat (ZMod 2) B.carrier 1 :=
    e₁ (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)
  change ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      ¬pB.carrier ≤ τ.carrier ∧
      g = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator pB τ
  rcases htriv with ⟨q, τ, hqτ, hq⟩
  let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
  let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
  have hqB : q'.carrier ≤ B.carrier := (e₁.symm q).2
  have hτB : τ'.carrier ≤ B.carrier := (eτ.symm τ).2
  have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ
          (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R := by
    intro R hRH
    exact belowPointOrHyperplaneIndicator q τ R (le_trans hRH hBH)
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
  by_cases hqp : q' = p
  · have hqeq : q = pB := by
      calc
        q = e₁ (e₁.symm q) := (e₁.apply_symm_apply q).symm
        _ = e₁ (show B.Below 1 from ⟨p, le_trans hpH hBH⟩) := by
          congr
          apply Subtype.ext
          exact hqp
        _ = pB := rfl
    have hpBτ : ¬pB.carrier ≤ τ.carrier := by
      intro hpτ
      apply hqτ
      rw [← hqeq] at hpτ
      exact hpτ
    exact ⟨τ, hpBτ, by simpa [hqeq] using hq⟩
  · by_cases hHτ : H.carrier ≤ τ'.carrier
    · obtain ⟨R, hRH, hpR, hRπ⟩ :=
        exists_subflat_below_mixed_zero H p π hpH hk hkn
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRπ, hRτ] at heval
    · by_cases hqH : q'.carrier ≤ H.carrier
      · obtain ⟨R, hRH, hpR, hqR, hRτ⟩ :=
          exists_subflat_below_mixed_positive_witness H p q' hpH hqH
            (Ne.symm hqp) τ' hHτ hk hkn
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
          hrestrict R hRH
        rw [hq] at heval
        change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqR, hRτ] at heval
      · obtain ⟨z, hzH, hzτ⟩ : ∃ z : V, z ∈ H.carrier ∧ z ∉ τ'.carrier := by
          by_contra hnone
          apply hHτ
          intro z hzH
          by_contra hzτ
          exact hnone ⟨z, hzH, hzτ⟩
        have hz0 : z ≠ 0 := by
          intro hz
          apply hzτ
          rw [hz]
          exact τ'.carrier.zero_mem
        let r : LinFlat (ZMod 2) V 1 := {
          carrier := Submodule.span (ZMod 2) ({z} : Set V)
          finrank_eq := by rw [finrank_span_singleton hz0]
        }
        have hrH : r.carrier ≤ H.carrier :=
          (Submodule.span_singleton_le_iff_mem z H.carrier).2 hzH
        by_cases hrp : r = p
        · obtain ⟨R, hRH, hpR⟩ :=
            exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
          have hqnotR : ¬q'.carrier ≤ R.carrier := by
            intro hqR
            exact hqH (le_trans hqR hRH)
          have hzR : z ∈ R.carrier := by
            have hz_r : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
            rw [hrp] at hz_r
            exact hpR hz_r
          have hRτ : ¬R.carrier ≤ τ'.carrier := by
            intro hRτ
            exact hzτ (hRτ hzR)
          let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
          have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
            hrestrict R hRH
          rw [hq] at heval
          change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
            Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
          rw [htrans R hRH] at heval
          simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqnotR, hRτ] at heval
        · obtain ⟨R, hRH, hpR, hrR⟩ :=
            exists_subflat_below_contains_two_points H p r hpH hrH
              (Ne.symm hrp) hk hk_le_h
          have hqnotR : ¬q'.carrier ≤ R.carrier := by
            intro hqR
            exact hqH (le_trans hqR hRH)
          have hzR : z ∈ R.carrier := by
            exact hrR (Submodule.subset_span (Set.mem_singleton z))
          have hRτ : ¬R.carrier ≤ τ'.carrier := by
            intro hRτ
            exact hzτ (hRτ hzR)
          let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
          have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
            hrestrict R hRH
          rw [hq] at heval
          change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
            Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
          rw [htrans R hRH] at heval
          simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqnotR, hRτ] at heval

/-- A target of the form `1 - (q⁺ ∨ ρ⁺)` cannot agree with a source `p⁺ ∨ π⁺` on the common
section.  When `q` lies in `H`, a flat containing both points gives the contradiction; otherwise
the three-way avoidance witness supplies the common flat. -/
theorem adjacent_mixed_complement_impossible [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2)) (hπH : π.carrier ≤ H.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ q : LinFlat (ZMod 2) B.carrier 1,
      ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
        ¬q.carrier ≤ τ.carrier ∧
        g = fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ L)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) : False := by
  let e₁ := LinFlat.belowEquivSubspace B (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
  rcases htriv with ⟨q, τ, hqτ, hq⟩
  let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
  let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
  have hτB : τ'.carrier ≤ B.carrier := (eτ.symm τ).2
  have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ
          (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R := by
    intro R hRH
    exact belowPointOrHyperplaneIndicator q τ R (le_trans hRH hBH)
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
  by_cases hqH : q'.carrier ≤ H.carrier
  · by_cases hqp : q' = p
    · obtain ⟨R, hRH, hpR⟩ :=
        exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
      have hqR : q'.carrier ≤ R.carrier := by
        rw [hqp]
        exact hpR
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqR] at heval
    · obtain ⟨R, hRH, hpR, hqR⟩ :=
        exists_subflat_below_contains_two_points H p q' hpH hqH
          (Ne.symm hqp) hk hk_le_h
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqR] at heval
  · by_cases hHτ : H.carrier ≤ τ'.carrier
    · obtain ⟨R, hRH, hpR⟩ :=
        exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
      have hqnotR : ¬q'.carrier ≤ R.carrier := by
        intro hqR
        exact hqH (le_trans hqR hRH)
      have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqnotR, hRτ] at heval
    · let I : Submodule (ZMod 2) V := H.carrier ⊓ τ'.carrier
      have hsup : H.carrier ⊔ τ'.carrier = B.carrier := by
        apply le_antisymm
        · exact sup_le hBH hτB
        · have hmono : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) ≤
              Module.finrank (ZMod 2) B.carrier :=
            Submodule.finrank_mono (sup_le hBH hτB)
          have hlefin : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) ≤ n := by
            simpa [B.finrank_eq] using hmono
          have hmonoH : Module.finrank (ZMod 2) H.carrier ≤
              Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) :=
            Submodule.finrank_mono le_sup_left
          have hgefin : n - 1 ≤ Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) := by
            simpa [H.finrank_eq] using hmonoH
          have hcases : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) = n - 1 ∨
              Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) = n := by
            omega
          rcases hcases with hcase | hcase
          · have hHeq : H.carrier = H.carrier ⊔ τ'.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq le_sup_left
              rw [H.finrank_eq, hcase]
            have htH : τ'.carrier ≤ H.carrier := by
              calc
                τ'.carrier ≤ H.carrier ⊔ τ'.carrier := le_sup_right
                _ = H.carrier := hHeq.symm
            have htHeq : τ'.carrier = H.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq htH
              rw [τ'.finrank_eq, H.finrank_eq]
            exact False.elim (hHτ (by simp [htHeq]))
          · have hEq : H.carrier ⊔ τ'.carrier = B.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq (sup_le hBH hτB)
              rw [hcase, B.finrank_eq]
            exact hEq.symm ▸ le_rfl
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq H.carrier τ'.carrier
      have hsupfin : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) =
          Module.finrank (ZMod 2) B.carrier :=
        congrArg (fun S : Submodule (ZMod 2) V => Module.finrank (ZMod 2) S) hsup
      rw [hsupfin] at hsum
      have hsumB : Module.finrank (ZMod 2) B.carrier + Module.finrank (ZMod 2) ↥I =
          Module.finrank (ZMod 2) H.carrier + Module.finrank (ZMod 2) τ'.carrier := by
        simpa [I] using hsum
      rw [B.finrank_eq, H.finrank_eq, τ'.finrank_eq] at hsumB
      have hIfin : Module.finrank (ZMod 2) I = n - 2 := by omega
      let ρ : LinFlat (ZMod 2) V (n - 2) := {
        carrier := I
        finrank_eq := hIfin
      }
      have hρH : ρ.carrier ≤ H.carrier := inf_le_left
      obtain ⟨R, hRH, hpR, hRπ, hRρ⟩ :=
        exists_subflat_below_avoiding_point_and_two_hyperplanes H p π ρ
          hpH hπH hρH hpπ (by omega) (by omega) hk_lt_h
      have hqnotR : ¬q'.carrier ≤ R.carrier := by
        intro hqR
        exact hqH (le_trans hqR hRH)
      have hRτ : ¬R.carrier ≤ τ'.carrier := by
        intro hRτ
        apply hRρ
        change R.carrier ≤ H.carrier ⊓ τ'.carrier
        exact le_inf hRH hRτ
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRπ, hqnotR, hRτ] at heval

/-- A target `q⁺` or `1 - q⁺` cannot agree with a source `p⁺ ∨ π⁺` on all common `k`-flats.  For
`q⁺`, a flat containing `p` separates them unless `q = p`; in that case a flat inside the source
hyperplane does. -/
theorem adjacent_mixed_point_impossible [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2)) (hπH : π.carrier ≤ H.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ q : LinFlat (ZMod 2) B.carrier 1,
      g = Grassmann.DegreeOne.GrassmannGraph.pointIndicator q)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) : False := by
  let e₁ := LinFlat.belowEquivSubspace B (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  rcases htriv with ⟨q, hq⟩
  let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
  have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator q
          (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator q' R := by
    intro R hRH
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have hInd := belowPointIndicator (A := B) (eₖ LR) q
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
    have hRback := eₖ.symm_apply_apply LR
    have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
      (congrArg Subtype.val hRback)
    rw [hRcar] at hInd
    exact hInd.symm
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
  have hk_le_pi : k ≤ n - 2 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : k + 2 ≤ n := by
      have htwo' : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
      omega
    exact Nat.le_sub_of_add_le htwo
  by_cases hqH : q'.carrier ≤ H.carrier
  · by_cases hqp : q' = p
    · let Z : LinFlat (ZMod 2) V 0 := {
        carrier := ⊥
        finrank_eq := by simp
      }
      let Pπ : LinFlat (ZMod 2) V (k + ((n - 2) - k)) := {
        carrier := π.carrier
        finrank_eq := by rw [π.finrank_eq]; omega
      }
      obtain ⟨R, _hZR, hRPπ⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
        (K := ZMod 2) (V := V) Z Pπ bot_le (by omega)
      have hRπ : R.carrier ≤ π.carrier := by simpa [Pπ] using hRPπ
      have hRH : R.carrier ≤ H.carrier := le_trans hRπ hπH
      have hqnotR : ¬q'.carrier ≤ R.carrier := by
        intro hqR
        apply hpπ
        have hpR : p.carrier ≤ R.carrier := by simpa [hqp] using hqR
        exact le_trans hpR hRπ
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hqnotR, hRπ] at heval
    · obtain ⟨R, hRH, hpR, hqR⟩ :=
        exists_subflat_below_contains_avoiding_point H p q' hpH hqH
          (Ne.symm hqp) (by omega) hk_lt_h
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqR] at heval
  · obtain ⟨R, hRH, hpR⟩ :=
      exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
    have hqnotR : ¬q'.carrier ≤ R.carrier := by
      intro hqR
      exact hqH (le_trans hqR hRH)
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
      hrestrict R hRH
    rw [hq] at heval
    change Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
    rw [htrans R hRH] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqnotR] at heval

/-- A target `1 - q⁺` cannot agree with a source `p⁺ ∨ π⁺`: a flat containing `p` separates
them when `q` lies in `H`, and a flat on which the source vanishes when `q` lies outside `H`. -/
theorem adjacent_mixed_point_complement_impossible [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ q : LinFlat (ZMod 2) B.carrier 1,
      g = fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.pointIndicator q L)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) : False := by
  let e₁ := LinFlat.belowEquivSubspace B (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  rcases htriv with ⟨q, hq⟩
  let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
  have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator q
          (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator q' R := by
    intro R hRH
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have hInd := belowPointIndicator (A := B) (eₖ LR) q
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
    have hRback := eₖ.symm_apply_apply LR
    have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
      (congrArg Subtype.val hRback)
    rw [hRcar] at hInd
    exact hInd.symm
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
  by_cases hqH : q'.carrier ≤ H.carrier
  · by_cases hqp : q' = p
    · obtain ⟨R, hRH, hpR⟩ :=
        exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
      have hqR : q'.carrier ≤ R.carrier := by
        rw [hqp]
        exact hpR
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqR] at heval
    · obtain ⟨R, hRH, hpR, hqR⟩ :=
        exists_subflat_below_contains_two_points H p q' hpH hqH
          (Ne.symm hqp) hk hk_le_h
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
        hrestrict R hRH
      rw [hq] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hqR] at heval
  · obtain ⟨R, hRH, hpR, hRπ⟩ :=
      exists_subflat_below_mixed_zero H p π hpH hk hkn
    have hqnotR : ¬q'.carrier ≤ R.carrier := by
      intro hqR
      exact hqH (le_trans hqR hRH)
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
      hrestrict R hRH
    rw [hq] at heval
    change 1 - Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
    rw [htrans R hRH] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRπ, hqnotR] at heval

/-- A target `ρ⁺` cannot agree with a source `p⁺ ∨ π⁺`: if `ρ` contains `H`, the witness of
`exists_subflat_below_mixed_zero` separates the values; otherwise a flat containing `p` and not
contained in `ρ` does. -/
theorem adjacent_mixed_hyperplane_impossible [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      g = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) : False := by
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
  rcases htriv with ⟨τ, hτ⟩
  let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
  have hτB : τ'.carrier ≤ B.carrier := (eτ.symm τ).2
  have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ
          (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R := by
    intro R hRH
    exact belowHyperplaneIndicator τ R (le_trans hRH hBH)
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
  by_cases hHτ : H.carrier ≤ τ'.carrier
  · obtain ⟨R, hRH, hpR, hRπ⟩ :=
      exists_subflat_below_mixed_zero H p π hpH hk hkn
    have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
      hrestrict R hRH
    rw [hτ] at heval
    change Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
    rw [htrans R hRH] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRπ, hRτ] at heval
  · obtain ⟨R, hRH, hpR, hRτ⟩ :=
      exists_subflat_below_contains_point_outside_hyperplane H p hpH τ' hHτ hk hkn
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
      hrestrict R hRH
    rw [hτ] at heval
    change Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
    rw [htrans R hRH] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRτ] at heval

/-- A target `1 - ρ⁺` cannot agree with a source `p⁺ ∨ π⁺`: a flat containing `p` separates them
when `ρ` contains `H`, and the witness of `exists_subflat_below_mixed_zero_outside_hyperplane`
otherwise. -/
theorem adjacent_mixed_hyperplane_complement_impossible [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2)) (hπH : π.carrier ≤ H.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      g = fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ L)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) : False := by
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
  rcases htriv with ⟨τ, hτ⟩
  let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
  have hτB : τ'.carrier ≤ B.carrier := (eτ.symm τ).2
  have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ
          (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R := by
    intro R hRH
    exact belowHyperplaneIndicator τ R (le_trans hRH hBH)
  have hk_lt_h : k < n - 1 := by
    have hk_le_n : k ≤ n := by
      by_contra h
      have hnk : n ≤ k := Nat.le_of_not_ge h
      have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      omega
    have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
    apply Nat.lt_sub_iff_add_lt.mpr
    omega
  have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
  by_cases hHτ : H.carrier ≤ τ'.carrier
  · obtain ⟨R, hRH, hpR⟩ :=
      exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
    have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
      hrestrict R hRH
    rw [hτ] at heval
    change 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
    rw [htrans R hRH] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRτ] at heval
  · obtain ⟨R, hRH, hpR, hRπ, hRτ⟩ :=
      exists_subflat_below_mixed_zero_outside_hyperplane H B hBH τ' hτB p hpH π hπH
        hpπ hHτ hk hkn
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R :=
      hrestrict R hRH
    rw [hτ] at heval
    change 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R at heval
    rw [htrans R hRH] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRπ, hRτ] at heval

/-- A constant target cannot agree with a source `p⁺ ∨ π⁺` on the common section. -/
theorem adjacent_mixed_constant_impossible [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : g = (fun _ => (1 : ℝ)) ∨ g = (fun _ => (0 : ℝ)))
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) : False := by
  rcases htriv with hOne | hZero
  · obtain ⟨R, hRH, hpR, hRπ⟩ :=
      exists_subflat_below_mixed_zero H p π hpH hk hkn
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (LinFlat.belowEquivSubspace B (t := k) LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R := hrestrict R hRH
    rw [hOne] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRπ] at heval
  · have hk_lt_h : k < n - 1 := by
      have hk_le_n : k ≤ n := by
        by_contra h
        have hnk : n ≤ k := Nat.le_of_not_ge h
        have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
        omega
      have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
      apply Nat.lt_sub_iff_add_lt.mpr
      omega
    have hk_le_h : k ≤ n - 1 := Nat.le_of_lt hk_lt_h
    obtain ⟨R, hRH, hpR⟩ :=
      exists_subflat_below_contains_point H p hpH (by omega) hk_le_h
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval : g (LinFlat.belowEquivSubspace B (t := k) LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R := hrestrict R hRH
    rw [hZero] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR] at heval

/-- The `p⁺ ∨ π⁺` case of the propagation across adjacent maximal flats: a trivial restriction to
the neighbouring maximal flat that agrees with a source `p⁺ ∨ π⁺` is of the form `p⁺ ∨ π'⁺` with
the same point. -/
theorem adjacent_mixed_overlap [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (π : LinFlat (ZMod 2) V (n - 2)) (hπH : π.carrier ≤ H.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : Grassmann.DegreeOne.GrassmannGraph.IsTrivial
      (show Module.finrank (ZMod 2) B.carrier = n by exact B.finrank_eq) g)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π R) :
    ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace B (t := 1))
        (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)).carrier ≤ τ.carrier ∧
      g = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
        ((LinFlat.belowEquivSubspace B (t := 1))
          (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)) τ := by
  rcases htriv with hOne | hRest
  · exact (adjacent_mixed_constant_impossible H B hBH p hpH π hk hkn g
      (Or.inl hOne) hrestrict).elim
  rcases hRest with hZero | hRest
  · exact (adjacent_mixed_constant_impossible H B hBH p hpH π hk hkn g
      (Or.inr hZero) hrestrict).elim
  rcases hRest with hPoint | hRest
  · rcases hPoint with ⟨q, hq | hq⟩
    · exact (adjacent_mixed_point_impossible H B hBH p hpH π hπH hpπ hk hkn g
        ⟨q, hq⟩ hrestrict).elim
    · exact (adjacent_mixed_point_complement_impossible H B hBH p hpH π hk hkn g
        ⟨q, hq⟩ hrestrict).elim
  rcases hRest with hHyper | hMix
  · rcases hHyper with ⟨τ, hτ | hτ⟩
    · exact (adjacent_mixed_hyperplane_impossible H B hBH p hpH π hk hkn g
        ⟨τ, hτ⟩ hrestrict).elim
    · exact (adjacent_mixed_hyperplane_complement_impossible H B hBH p hpH π hπH hpπ hk hkn g
        ⟨τ, hτ⟩ hrestrict).elim
  rcases hMix with ⟨q, τ, hqτ, hq | hq⟩
  · exact adjacent_mixed_positive_overlap H B hBH p hpH π hk hkn g
      ⟨q, τ, hqτ, hq⟩ hrestrict
  · exact (adjacent_mixed_complement_impossible H B hBH p hpH π hπH hpπ hk hkn g
      ⟨q, τ, hqτ, hq⟩ hrestrict).elim

/-- The case of a point target `q⁺` or `1 - q⁺` in the propagation of a source `p⁺` across
adjacent maximal flats: the target is `p⁺`.  The hyperplane and mixed targets are treated
separately. -/
theorem adjacent_point_or_complement_overlap [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ q : LinFlat (ZMod 2) B.carrier 1,
      g = Grassmann.DegreeOne.GrassmannGraph.pointIndicator q ∨
      g = fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.pointIndicator q L)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R) :
    g = Grassmann.DegreeOne.GrassmannGraph.pointIndicator
      ((LinFlat.belowEquivSubspace B (t := 1))
        (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)) := by
  let eB₁ := LinFlat.belowEquivSubspace B (t := 1)
  let eBₖ := LinFlat.belowEquivSubspace B (t := k)
  let pB : LinFlat (ZMod 2) B.carrier 1 :=
    eB₁ (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)
  change g = Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB
  have htrans : ∀ (q : LinFlat (ZMod 2) B.carrier 1)
      (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eBₖ
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (eB₁.symm q).1 R := by
    intro q R hRH
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have hInd := belowPointIndicator (A := B) (eBₖ LR) q
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
    have hRback := eBₖ.symm_apply_apply LR
    have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
      (congrArg Subtype.val hRback)
    rw [hRcar] at hInd
    exact hInd.symm
  have hk_lt : k < n - 1 := by omega
  have hk_le : k ≤ n - 1 := by omega
  rcases htriv with ⟨q, hq | hq⟩
  · by_cases hqH : (eB₁.symm q).1.carrier ≤ H.carrier
    · by_cases hqp : (eB₁.symm q).1 = p
      · have hqeq : q = pB := by
          calc
            q = eB₁ (eB₁.symm q) := (eB₁.apply_symm_apply q).symm
            _ = eB₁ (show B.Below 1 from ⟨p, le_trans hpH hBH⟩) := by
              congr
              apply Subtype.ext
              exact hqp
            _ = pB := rfl
        rw [hqeq] at hq
        exact hq
      · obtain ⟨R, hRH, hpR, hqR⟩ :=
          exists_subflat_below_contains_avoiding_point H p (eB₁.symm q).1
            hpH hqH (Ne.symm hqp) (by omega) hk_lt
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval : g (eBₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
          exact hrestrict R hRH
        have hqval := congrFun hq (eBₖ LR)
        rw [hqval, htrans q R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqR, hpR] at heval
    · obtain ⟨R, hRH, hpR⟩ :=
        exists_subflat_below_contains_point H p hpH (by omega) hk_le
      have hqnotR : ¬ (eB₁.symm q).1.carrier ≤ R.carrier :=
        fun hqR => hqH (le_trans hqR hRH)
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eBₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
        exact hrestrict R hRH
      have hqval := congrFun hq (eBₖ LR)
      rw [hqval, htrans q R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqnotR, hpR] at heval
  · by_cases hqH : (eB₁.symm q).1.carrier ≤ H.carrier
    · by_cases hqp : (eB₁.symm q).1 = p
      · obtain ⟨R, hRH, hpR⟩ :=
          exists_subflat_below_contains_point H p hpH (by omega) hk_le
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval : g (eBₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
          exact hrestrict R hRH
        have hqval := congrFun hq (eBₖ LR)
        rw [hqval, htrans q R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqp, hpR] at heval
      · obtain ⟨R, hRH, hpR, hqR⟩ :=
          exists_subflat_below_contains_two_points H p (eB₁.symm q).1
            hpH hqH (Ne.symm hqp) (by omega) hk_le
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval : g (eBₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
          exact hrestrict R hRH
        have hqval := congrFun hq (eBₖ LR)
        rw [hqval, htrans q R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqR, hpR] at heval
    · obtain ⟨R, hRH, hpR⟩ :=
        exists_subflat_below_avoiding_point H p hpH hk_lt
      have hqnotR : ¬ (eB₁.symm q).1.carrier ≤ R.carrier :=
        fun hqR => hqH (le_trans hqR hRH)
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eBₖ LR) = Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
        exact hrestrict R hRH
      have hqval := congrFun hq (eBₖ LR)
      rw [hqval, htrans q R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqnotR, hpR] at heval

/-- Part (a) of Lemma 5.4 across one pair of adjacent maximal flats: if the source restriction
is `p⁺`, so is the target restriction.  The common-section value `p⁺` excludes every
non-point trivial target by one incidence witness; point targets are handled by
`adjacent_point_or_complement_overlap`. -/
theorem adjacent_point_overlap [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpH : p.carrier ≤ H.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : Grassmann.DegreeOne.GrassmannGraph.IsTrivial
      (show Module.finrank (ZMod 2) B.carrier = n by exact B.finrank_eq) g)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R) :
    g = Grassmann.DegreeOne.GrassmannGraph.pointIndicator
      ((LinFlat.belowEquivSubspace B (t := 1))
        (show B.Below 1 from ⟨p, le_trans hpH hBH⟩)) := by
  have hk_lt : k < n - 1 := by omega
  have hk_le : k ≤ n - 1 := by omega
  rcases htriv with hOne | hRest
  · exfalso
    obtain ⟨R, hRH, hpR⟩ := exists_subflat_below_avoiding_point H p hpH hk_lt
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval := hrestrict R hRH
    rw [hOne] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR] at heval
  rcases hRest with hZero | hRest
  · exfalso
    obtain ⟨R, hRH, hpR⟩ :=
      exists_subflat_below_contains_point H p hpH (by omega) hk_le
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval := hrestrict R hRH
    rw [hZero] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR] at heval
  rcases hRest with hPoint | hRest
  · exact adjacent_point_or_complement_overlap H B hBH p hpH hk hkn g hPoint hrestrict
  rcases hRest with hHyper | hMix
  · rcases hHyper with ⟨τ, hτ | hτ⟩
    · exfalso
      let eₖ := LinFlat.belowEquivSubspace B (t := k)
      let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
      let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
      have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
          Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ
              (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
            Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R := by
        intro R hRH
        exact belowHyperplaneIndicator τ R (le_trans hRH hBH)
      by_cases hHτ : H.carrier ≤ τ'.carrier
      · obtain ⟨R, hRH, hpR⟩ := exists_subflat_below_avoiding_point H p hpH hk_lt
        have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval := hrestrict R hRH
        rw [hτ] at heval
        change Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR, hRτ] at heval
      · obtain ⟨R, hRH, hpR, hRτ⟩ :=
          exists_subflat_below_contains_point_outside_hyperplane H p hpH τ' hHτ hk hkn
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval := hrestrict R hRH
        rw [hτ] at heval
        change Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR, hRτ] at heval
    · exfalso
      let eₖ := LinFlat.belowEquivSubspace B (t := k)
      let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
      let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
      have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
          Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ
              (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
            Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R := by
        intro R hRH
        exact belowHyperplaneIndicator τ R (le_trans hRH hBH)
      by_cases hHτ : H.carrier ≤ τ'.carrier
      · obtain ⟨R, hRH, hpR⟩ :=
          exists_subflat_below_contains_point H p hpH (by omega) hk_le
        have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval := hrestrict R hRH
        rw [hτ] at heval
        change 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR, hRτ] at heval
      · obtain ⟨R, hRH, hpR, hRτ⟩ :=
          exists_subflat_below_avoiding_point_outside_hyperplane H p hpH τ' hHτ hk hkn
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval := hrestrict R hRH
        rw [hτ] at heval
        change 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR, hRτ] at heval
  rcases hMix with ⟨q, τ, hqτ, hq | hq⟩
  · exfalso
    let e₁ := LinFlat.belowEquivSubspace B (t := 1)
    let eₖ := LinFlat.belowEquivSubspace B (t := k)
    let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
    let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
    let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
    have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ
            (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R := by
      intro R hRH
      exact belowPointOrHyperplaneIndicator q τ R (le_trans hRH hBH)
    by_cases hHτ : H.carrier ≤ τ'.carrier
    · obtain ⟨R, hRH, hpR⟩ := exists_subflat_below_avoiding_point H p hpH hk_lt
      have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval := hrestrict R hRH
      rw [hq] at heval
      change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR, hRτ] at heval
    · by_cases hqp : q' = p
      · have hpτ : ¬p.carrier ≤ τ'.carrier := by
          intro hpτ
          apply hqτ
          have hInd := belowPointIndicator (A := B) τ q
          simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
          have hq'τ' : (e₁.symm q).1.carrier ≤ (eτ.symm τ).1.carrier := by
            change q'.carrier ≤ τ'.carrier
            simpa [hqp] using hpτ
          have hqtau : q.carrier ≤ τ.carrier := by
            by_contra hqtau
            simp [hqtau] at hInd
            exact hInd hq'τ'
          exact hqtau
        obtain ⟨ρ, hρeq⟩ :=
          exists_adjacent_hyperplane_intersection H B τ' hBH (eτ.symm τ).2 hHτ
        let Z : LinFlat (ZMod 2) V 0 := { carrier := ⊥, finrank_eq := by simp }
        let Pρ : LinFlat (ZMod 2) V (k + ((n - 2) - k)) := {
          carrier := ρ.carrier
          finrank_eq := by rw [ρ.finrank_eq]; omega
        }
        obtain ⟨R, _hZR, hRρ⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
          (K := ZMod 2) (V := V) Z Pρ bot_le (by omega)
        have hRH : R.carrier ≤ H.carrier := by rw [hρeq] at hRρ; exact le_trans hRρ inf_le_left
        have hRτ : R.carrier ≤ τ'.carrier := by rw [hρeq] at hRρ; exact le_trans hRρ inf_le_right
        have hpR : ¬p.carrier ≤ R.carrier := by
          intro hpR
          exact hpτ (le_trans hpR (le_trans hRτ le_rfl))
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval := hrestrict R hRH
        rw [hq] at heval
        change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator,
          hpR, hqp, hRτ] at heval
      · by_cases hqH : q'.carrier ≤ H.carrier
        · obtain ⟨R, hRH, hpR, hqR, hRτ⟩ :=
            exists_subflat_below_mixed_positive_witness H p q' hpH hqH
              (Ne.symm hqp) τ' hHτ hk hkn
          let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
          have heval := hrestrict R hRH
          rw [hq] at heval
          change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
          rw [htrans R hRH] at heval
          simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator,
            hpR, hqR, hRτ] at heval
        · obtain ⟨R, hRH, hpR, hRτ⟩ :=
            exists_subflat_below_contains_point_outside_hyperplane H p hpH τ' hHτ hk hkn
          have hqR : ¬q'.carrier ≤ R.carrier := fun hqR => hqH (le_trans hqR hRH)
          let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
          have heval := hrestrict R hRH
          rw [hq] at heval
          change Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
          rw [htrans R hRH] at heval
          simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator,
            hpR, hqR, hRτ] at heval
  · exfalso
    let e₁ := LinFlat.belowEquivSubspace B (t := 1)
    let eₖ := LinFlat.belowEquivSubspace B (t := k)
    let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
    let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
    let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
    have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ
            (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R := by
      intro R hRH
      exact belowPointOrHyperplaneIndicator q τ R (le_trans hRH hBH)
    by_cases hHτ : H.carrier ≤ τ'.carrier
    · obtain ⟨R, hRH, hpR⟩ :=
        exists_subflat_below_contains_point H p hpH (by omega) hk_le
      have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval := hrestrict R hRH
      rw [hq] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR, hRτ] at heval
    · by_cases hqH : q'.carrier ≤ H.carrier
      · by_cases hqp : q' = p
        · obtain ⟨R, hRH, hpR, hRτ⟩ :=
            exists_subflat_below_avoiding_point_outside_hyperplane H p hpH τ' hHτ hk hkn
          let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
          have heval := hrestrict R hRH
          rw [hq] at heval
          change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
          rw [htrans R hRH] at heval
          simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator,
            hpR, hqp, hRτ] at heval
        · obtain ⟨R, hRH, hpR, hqR⟩ :=
            exists_subflat_below_contains_two_points H p q' hpH hqH
              (fun h => hqp h.symm) hk (by omega)
          let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
          have heval := hrestrict R hRH
          rw [hq] at heval
          change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
          rw [htrans R hRH] at heval
          simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator,
            hpR, hqR] at heval
      · obtain ⟨R, hRH, hpR, hRτ⟩ :=
          exists_subflat_below_avoiding_point_outside_hyperplane H p hpH τ' hHτ hk hkn
        have hqR : ¬q'.carrier ≤ R.carrier := fun hqR => hqH (le_trans hqR hRH)
        let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
        have heval := hrestrict R hRH
        rw [hq] at heval
        change 1 - Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, Grassmann.DegreeOne.GrassmannGraph.pointIndicator,
          hpR, hqR, hRτ] at heval

/-- The hyperplane case of the propagation across adjacent maximal flats: a section `π⁺` on the
common `(n - 1)`-flat cannot agree with a section `1 - ρ⁺` on the neighbouring maximal flat; the
two possible common intersections are separated by an explicit `k`-flat. -/
theorem adjacent_hyperplane_or_complement_overlap [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hπH : π.carrier ≤ H.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      g = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ ∨
      g = fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ L)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π R) :
    ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      g = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ := by
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
  rcases htriv with ⟨τ, hτ | hτ⟩
  · exact ⟨τ, hτ⟩
  · exfalso
    let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
    have hτB : τ'.carrier ≤ B.carrier := (eτ.symm τ).2
    have htrans : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ
          (eₖ (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R := by
      intro R hRH
      exact belowHyperplaneIndicator τ R (le_trans hRH hBH)
    have contradiction_for :
        ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
          R.carrier ≤ π.carrier → R.carrier ≤ τ'.carrier → False := by
      intro R hRH hRπ hRτ
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval : g (eₖ LR) = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π R := by
        exact hrestrict R hRH
      rw [hτ] at heval
      change 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π R at heval
      rw [htrans R hRH] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hRπ, hRτ] at heval
    by_cases hHτ : H.carrier ≤ τ'.carrier
    · let Z : LinFlat (ZMod 2) V 0 := {
        carrier := ⊥
        finrank_eq := by simp
      }
      let Pπ : LinFlat (ZMod 2) V (k + ((n - 2) - k)) := {
        carrier := π.carrier
        finrank_eq := by rw [π.finrank_eq]; omega
      }
      obtain ⟨R, _hZR, hRPπ⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
        (K := ZMod 2) (V := V) Z Pπ bot_le (by omega)
      have hRπ : R.carrier ≤ π.carrier := by simpa [Pπ] using hRPπ
      have hRτ : R.carrier ≤ τ'.carrier := le_trans hRπ (hπH.trans hHτ)
      exact contradiction_for R (le_trans hRπ hπH) hRπ hRτ
    · let I : Submodule (ZMod 2) V := H.carrier ⊓ τ'.carrier
      have hsup : H.carrier ⊔ τ'.carrier = B.carrier := by
        apply le_antisymm
        · exact sup_le hBH hτB
        · have hmono : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) ≤
              Module.finrank (ZMod 2) B.carrier :=
            Submodule.finrank_mono (sup_le hBH hτB)
          have hlefin : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) ≤ n := by
            simpa [B.finrank_eq] using hmono
          have hmonoH : Module.finrank (ZMod 2) H.carrier ≤
              Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) :=
            Submodule.finrank_mono le_sup_left
          have hgefin : n - 1 ≤ Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) := by
            simpa [H.finrank_eq] using hmonoH
          have hcases : Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) = n - 1 ∨
              Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) = n := by
            omega
          rcases hcases with hcase | hcase
          · have hHeq : H.carrier = H.carrier ⊔ τ'.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq le_sup_left
              rw [H.finrank_eq, hcase]
            have htH : τ'.carrier ≤ H.carrier := by
              calc
                τ'.carrier ≤ H.carrier ⊔ τ'.carrier := le_sup_right
                _ = H.carrier := hHeq.symm
            have htHeq : τ'.carrier = H.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq htH
              rw [τ'.finrank_eq, H.finrank_eq]
            exact False.elim (hHτ (by simp [htHeq]))
          · have hEq : H.carrier ⊔ τ'.carrier = B.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq (sup_le hBH hτB)
              rw [hcase, B.finrank_eq]
            exact hEq.symm ▸ le_rfl
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq H.carrier τ'.carrier
      have hsupfin :
          Module.finrank (ZMod 2) ↥(H.carrier ⊔ τ'.carrier) =
            Module.finrank (ZMod 2) B.carrier :=
        congrArg (fun S : Submodule (ZMod 2) V => Module.finrank (ZMod 2) S) hsup
      rw [hsupfin] at hsum
      have hsumB : Module.finrank (ZMod 2) B.carrier +
            Module.finrank (ZMod 2) ↥I =
          Module.finrank (ZMod 2) H.carrier +
            Module.finrank (ZMod 2) τ'.carrier := by
        simpa [I] using hsum
      rw [B.finrank_eq, H.finrank_eq, τ'.finrank_eq] at hsumB
      have hIfin : Module.finrank (ZMod 2) ↥I = n - 2 := by omega
      let ρ : LinFlat (ZMod 2) V (n - 2) := {
        carrier := I
        finrank_eq := hIfin
      }
      have hρH : ρ.carrier ≤ H.carrier := inf_le_left
      have hρτ : ρ.carrier ≤ τ'.carrier := inf_le_right
      by_cases hρπ : ρ.carrier = π.carrier
      · let Z : LinFlat (ZMod 2) V 0 := {
          carrier := ⊥
          finrank_eq := by simp
        }
        let Pπ : LinFlat (ZMod 2) V (k + ((n - 2) - k)) := {
          carrier := π.carrier
          finrank_eq := by rw [π.finrank_eq]; omega
        }
        obtain ⟨R, _hZR, hRPπ⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
          (K := ZMod 2) (V := V) Z Pπ bot_le (by omega)
        have hRπ : R.carrier ≤ π.carrier := by simpa [Pπ] using hRPπ
        have hRρ : R.carrier ≤ ρ.carrier := by
          rw [hρπ]
          exact hRπ
        have hRτ : R.carrier ≤ τ'.carrier := le_trans hRρ hρτ
        exact contradiction_for R (le_trans hRπ hπH) hRπ hRτ
      · have hk_sep : 1 ≤ k := by omega
        have hkh_sep : k ≤ (n - 1) - 1 := by omega
        obtain ⟨R, hRH, hRπ, hRρ⟩ :=
          exists_subflat_below_outside_two_hyperplanes H π ρ hπH hρH
            (fun h => hρπ h.symm) hk_sep hkh_sep
        have hRτ : ¬R.carrier ≤ τ'.carrier := by
          intro hRτ
          apply hRρ
          exact le_inf hRH hRτ
        have heval : g (eₖ ⟨R, le_trans hRH hBH⟩) =
            Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π R := by
          exact hrestrict R hRH
        rw [hτ] at heval
        change 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ
            (eₖ ⟨R, le_trans hRH hBH⟩) =
          Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π R at heval
        rw [htrans R hRH] at heval
        simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hRπ, hRτ] at heval

/-- A section `π⁺` on the common `(n - 1)`-flat cannot agree with a constant target section.  The
constants `0` and `1` are separated by a common `k`-flat outside and inside the source
`(n - 2)`-flat, respectively. -/
theorem adjacent_hyperplane_constant_impossible [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hπH : π.carrier ≤ H.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : g = (fun _ => (1 : ℝ)) ∨ g = (fun _ => (0 : ℝ)))
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π R) : False := by
  rcases htriv with hOne | hZero
  · obtain ⟨R, hRH, hRπ⟩ :=
      exists_subflat_below_outside_hyperplane_of_codim_one H π
        (show 1 ≤ k by omega) (by omega)
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval := hrestrict R hRH
    rw [hOne] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hRπ] at heval
  · let Z : LinFlat (ZMod 2) V 0 := {
        carrier := ⊥
        finrank_eq := by simp
      }
    let Pπ : LinFlat (ZMod 2) V (k + ((n - 2) - k)) := {
      carrier := π.carrier
      finrank_eq := by rw [π.finrank_eq]; omega
    }
    obtain ⟨R, _hZR, hRπ⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
      (K := ZMod 2) (V := V) Z Pπ bot_le (by omega)
    have hRπ' : R.carrier ≤ π.carrier := by simpa [Pπ] using hRπ
    have hRH : R.carrier ≤ H.carrier := le_trans hRπ' hπH
    let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
    have heval := hrestrict R hRH
    rw [hZero] at heval
    simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hRπ'] at heval

/-- Hyperplane propagation across adjacent maximal flats, anchored at a point: if the common
section on the `(n - 1)`-flat `H` is `π⁺` and `p` is a point of `H` outside `π`, then a target
restriction of the form `τ⁺` or `1 - τ⁺` is `τ⁺` for a hyperplane `τ` not containing `p`. -/
theorem adjacent_hyperplane_overlap_preserves_nonincidence [Fintype V] {n k : ℕ}
    (H : LinFlat (ZMod 2) V (n - 1))
    (B : LinFlat (ZMod 2) V n)
    (hBH : H.carrier ≤ B.carrier)
    (π : LinFlat (ZMod 2) V (n - 2))
    (hπH : π.carrier ≤ H.carrier)
    (p : LinFlat (ZMod 2) V 1)
    (hpH : p.carrier ≤ H.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (g : LinFlat (ZMod 2) B.carrier k → ℝ)
    (htriv : ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      g = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ ∨
      g = fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ L)
    (hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
      g ((LinFlat.belowEquivSubspace B (t := k))
        (show B.Below k from ⟨R, le_trans hRH hBH⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π R) :
    ∃ τ : LinFlat (ZMod 2) B.carrier (n - 1),
      ¬p.carrier ≤
        ((LinFlat.belowEquivSubspace B (t := n - 1)).symm τ).1.carrier ∧
      g = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ := by
  obtain ⟨τ, hτ⟩ := adjacent_hyperplane_or_complement_overlap H B hBH π hπH hk hkn
    g htriv hrestrict
  let eₖ := LinFlat.belowEquivSubspace B (t := k)
  let eτ := LinFlat.belowEquivSubspace B (t := n - 1)
  let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
  have hτB : τ'.carrier ≤ B.carrier := (eτ.symm τ).2
  have hpτ' : ¬p.carrier ≤ τ'.carrier := by
    intro hpτ'
    have contradiction_for :
        ∀ (R : LinFlat (ZMod 2) V k),
          R.carrier ≤ H.carrier →
          p.carrier ≤ R.carrier →
          R.carrier ≤ τ'.carrier →
          (R.carrier ≤ π.carrier → False) → False := by
      intro R hRH hpR hRτ hRπ
      let LR : B.Below k := ⟨R, le_trans hRH hBH⟩
      have heval := hrestrict R hRH
      rw [hτ] at heval
      have htrans := belowHyperplaneIndicator τ R (le_trans hRH hBH)
      have hτR : Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ (eₖ LR) =
          Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R := htrans
      rw [hτR] at heval
      simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hRτ] at heval
      exact hRπ heval
    by_cases hHτ : H.carrier ≤ τ'.carrier
    · obtain ⟨R, hRH, hpR⟩ :=
        exists_subflat_below_contains_point (h := n - 1) (k := k) H p hpH
          (by omega) (by
            have hk_le_n : k ≤ n := by
              by_contra h
              have hnk : n ≤ k := Nat.le_of_not_ge h
              have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
              omega
            have htwo : k + 2 ≤ n := by
              have htwo' : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
              omega
            apply Nat.le_sub_of_add_le
            omega)
      have hRτ : R.carrier ≤ τ'.carrier := le_trans hRH hHτ
      have hRπ : ¬R.carrier ≤ π.carrier := by
        intro hRπ
        exact hpπ (le_trans hpR hRπ)
      exact contradiction_for R hRH hpR hRτ hRπ
    · obtain ⟨ρ, hρeq⟩ := exists_adjacent_hyperplane_intersection H B τ'
        hBH hτB hHτ
      have hpρ : p.carrier ≤ ρ.carrier := by
        rw [hρeq]
        exact le_inf hpH hpτ'
      have hρH : ρ.carrier ≤ H.carrier := by
        rw [hρeq]
        exact inf_le_left
      obtain ⟨R, hRρ, hpR⟩ :=
        exists_subflat_below_contains_point (h := n - 2) (k := k) ρ p hpρ
          (by omega) (by
            have hk_le_n : k ≤ n := by
              by_contra h
              have hnk : n ≤ k := Nat.le_of_not_ge h
              have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
              omega
            have htwo : k + 2 ≤ n := by
              have htwo' : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
              omega
            exact Nat.le_sub_of_add_le htwo)
      have hRτ : R.carrier ≤ τ'.carrier := by
        rw [hρeq] at hRρ
        exact le_trans hRρ inf_le_right
      have hRπ : ¬R.carrier ≤ π.carrier := by
        intro hRπ
        exact hpπ (le_trans hpR hRπ)
      exact contradiction_for R (le_trans hRρ hρH) hpR hRτ hRπ
  exact ⟨τ, by simpa [τ'] using hpτ', hτ⟩

/-- A section `π⁺` propagates along the connected graph of maximal isotropic flats, keeping the
anchor point outside its hyperplane. -/
theorem polar_hyperplane_trans [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (A B : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hsections : ∀ X : MaximalIsotropicThroughPoint Q p n,
      ∃ τ : LinFlat (ZMod 2) X.1.carrier (n - 1),
        restrictToMaximal X.1 X.2.1 f = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ ∨
        restrictToMaximal X.1 X.2.1 f = fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ L)
    (hAhyper : ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace A.1 (t := 1))
          (show A.1.Below 1 from ⟨p, A.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal A.1 A.2.1 f =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π) :
    ∃ π : LinFlat (ZMod 2) B.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace B.1 (t := 1))
          (show B.1.Below 1 from ⟨p, B.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal B.1 B.2.1 f =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π := by
  have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p A B
  let P : MaximalIsotropicThroughPoint Q p n → Prop := fun X =>
    ∃ π : LinFlat (ZMod 2) X.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace X.1 (t := 1))
          (show X.1.Below 1 from ⟨p, X.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal X.1 X.2.1 f = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π
  have hprop : ∀ {X Y : MaximalIsotropicThroughPoint Q p n},
      FiniteGraph.Walk
        (fun U W : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent U.1 W.1) X Y →
      P X → P Y := by
    intro X Y w
    induction w with
    | nil X => exact id
    | cons hXY rest ih =>
        rename_i X Y Z
        intro hX
        apply ih
        rcases hX with ⟨πX, hpXπ, hXeq⟩
        let H : LinFlat (ZMod 2) V (n - 1) :=
          LinFlat.infPredFlat X.1 Y.1 hXY
        have hXH : H.carrier ≤ X.1.carrier :=
          LinFlat.infPredFlat_le_left X.1 Y.1 hXY
        have hYH : H.carrier ≤ Y.1.carrier :=
          LinFlat.infPredFlat_le_right X.1 Y.1 hXY
        let eX₁ := LinFlat.belowEquivSubspace X.1 (t := 1)
        let eXₖ := LinFlat.belowEquivSubspace X.1 (t := k)
        let eXτ := LinFlat.belowEquivSubspace X.1 (t := n - 1)
        let pX := eX₁ (show X.1.Below 1 from ⟨p, X.2.2⟩)
        let π' : LinFlat (ZMod 2) V (n - 1) := (eXτ.symm πX).1
        have hpXback := eX₁.symm_apply_apply
          (show X.1.Below 1 from ⟨p, X.2.2⟩)
        have hpXcar : (eX₁.symm pX).1.carrier = p.carrier := by
          exact congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
            (congrArg Subtype.val hpXback)
        have hπcar : (eXτ.symm πX).1.carrier = π'.carrier := rfl
        have hπX : π'.carrier ≤ X.1.carrier := (eXτ.symm πX).2
        have hpπ' : ¬p.carrier ≤ π'.carrier := by
          intro hpπ'
          have hInd := belowHyperplaneIndicator πX p
            (show p.carrier ≤ X.1.carrier from X.2.2)
          simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] at hInd
          have hleft : (eX₁.symm pX).1.carrier ≤
              (eXτ.symm πX).1.carrier := by
            rw [hpXcar, hπcar]
            exact hpπ'
          have htarget : pX.carrier ≤ πX.carrier := by
            by_contra htarget
            have hInd' := hInd
            change (if pX.carrier ≤ πX.carrier then (1 : ℝ) else 0) =
              (if p.carrier ≤ π'.carrier then 1 else 0) at hInd'
            rw [ite_eq_right htarget, ite_eq_left hpπ'] at hInd'
            norm_num at hInd'
          exact hpXπ htarget
        have hpH : p.carrier ≤ H.carrier := by
          change p.carrier ≤ X.1.carrier ⊓ Y.1.carrier
          exact le_inf X.2.2 Y.2.2
        have hHπ : ¬H.carrier ≤ π'.carrier := by
          intro hHπ
          exact hpπ' (le_trans hpH hHπ)
        obtain ⟨ρ, hρeq⟩ :=
          exists_adjacent_hyperplane_intersection H X.1 π' hXH hπX hHπ
        have hρH : ρ.carrier ≤ H.carrier := by
          rw [hρeq]
          exact inf_le_left
        have hpρ : ¬p.carrier ≤ ρ.carrier := by
          intro hpρ
          exact hpπ' (le_trans hpρ (by rw [hρeq]; exact inf_le_right))
        have hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
            restrictToMaximal Y.1 Y.2.1 f
              ((LinFlat.belowEquivSubspace Y.1 (t := k))
                (show Y.1.Below k from ⟨R, le_trans hRH hYH⟩)) =
              Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator ρ R := by
          intro R hRH
          have hagree := maximal_restrictions_agree_on_common_subflat
            X.1 Y.1 X.2.1 Y.2.1 R (le_trans hRH hXH) (le_trans hRH hYH) f
          have hXeval := congrFun hXeq
            (eXₖ (show X.1.Below k from ⟨R, le_trans hRH hXH⟩))
          have hInd := belowHyperplaneIndicator πX R
            (le_trans hRH hXH)
          have hρπ : R.carrier ≤ ρ.carrier ↔ R.carrier ≤ π'.carrier := by
            rw [hρeq]
            constructor
            · exact fun h => le_trans h inf_le_right
            · exact fun h => le_inf hRH h
          have hsource :
              Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator πX
                  (eXₖ (show X.1.Below k from ⟨R, le_trans hRH hXH⟩)) =
                Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator ρ R := by
            rw [hInd]
            simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator]
            rw [hπcar]
            simp [hρπ]
          rw [← hagree, hXeval, hsource]
        have htrivY := hsections Y
        rcases adjacent_hyperplane_overlap_preserves_nonincidence H Y.1 hYH ρ hρH p
            hpH hpρ hk hkn
            (restrictToMaximal Y.1 Y.2.1 f) htrivY hrestrict with
          ⟨τY, hpYτY, hYeq⟩
        have hpYlocal : ¬((LinFlat.belowEquivSubspace Y.1 (t := 1))
            (show Y.1.Below 1 from ⟨p, Y.2.2⟩)).carrier ≤ τY.carrier := by
          intro hpYlocal
          have hpYambient : p.carrier ≤
              ((LinFlat.belowEquivSubspace Y.1 (t := n - 1)).symm τY).1.carrier := by
            by_contra hpYambient
            have hleft : Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τY
                ((LinFlat.belowEquivSubspace Y.1 (t := 1))
                  (show Y.1.Below 1 from ⟨p, Y.2.2⟩)) = (1 : ℝ) := by
              simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hpYlocal]
            have hright : Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator
                ((LinFlat.belowEquivSubspace Y.1 (t := n - 1)).symm τY).1 p =
                (0 : ℝ) := by
              simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hpYambient]
            have hInd := belowHyperplaneIndicator τY p
              (show p.carrier ≤ Y.1.carrier from Y.2.2)
            rw [hleft, hright] at hInd
            norm_num at hInd
          exact hpYτY hpYambient
        exact ⟨τY, hpYlocal, hYeq⟩
  exact hprop hwalk hAhyper

/-- The first reduction `f ↦ f ∧ p⁻` of the paper preserves Boolean degree 1.  If every isotropic
`k`-space containing `p` has value one, this operation is the affine subtraction `f - p⁺`, and
the hypothesis is exactly what keeps the difference Boolean. -/
theorem isBooleanDegreeOne_polar_and_point_compl [Fintype V] {k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (p : LinFlat (ZMod 2) V 1)
    (hp : ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 1) :
    IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k))
      (fun S => f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S)) := by
  classical
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let coord : LinFlat (ZMod 2) V 1 → IsotropicSpace Q k → ℝ := fun q S =>
    Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (toLinFlat (Q := Q) (k := k) S)
  refine ⟨?_, c, (fun q => coeff q - if q = p then 1 else 0), ?_⟩
  · intro S
    by_cases hps : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier
    · left
      change f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S) = 0
      rw [hp S hps]
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hps]
    · rcases hbool S with h0 | h1
      · left
        change f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k) S) = 0
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hps, h0]
      · right
        change f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k) S) = 1
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hps, h1]
  · intro S
    have hsum :
        (∑ q : LinFlat (ZMod 2) V 1,
          (if q = p then (1 : ℝ) else 0) * coord q S) = coord p S := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [hqp]
      · intro hpnone
        exact False.elim (hpnone (Finset.mem_univ p))
    change f S - coord p S = c +
      ∑ q : LinFlat (ZMod 2) V 1, (coeff q - if q = p then 1 else 0) * coord q S
    rw [heq S]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    dsimp [coord, Function.comp_def]
    rw [hsum]
    ring

/-- The second reduction `f ↦ f ∨ p⁺` preserves Boolean degree 1.  If `f = 0` on every isotropic
`k`-space containing `p`, its affine form is `f + p⁺`. -/
theorem isBooleanDegreeOne_polar_or_point [Fintype V] {k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (p : LinFlat (ZMod 2) V 1)
    (hp : ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 0) :
    IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k))
      (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S)) := by
  classical
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let coord : LinFlat (ZMod 2) V 1 → IsotropicSpace Q k → ℝ := fun q S =>
    Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (toLinFlat (Q := Q) (k := k) S)
  refine ⟨?_, c, (fun q => coeff q + if q = p then 1 else 0), ?_⟩
  · intro S
    by_cases hps : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier
    · right
      change f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S) = 1
      rw [hp S hps]
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hps]
    · rcases hbool S with h0 | h1
      · left
        change f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k) S) = 0
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hps, h0]
      · right
        change f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k) S) = 1
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hps, h1]
  · intro S
    have hsum :
        (∑ q : LinFlat (ZMod 2) V 1,
          (if q = p then (1 : ℝ) else 0) * coord q S) = coord p S := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [hqp]
      · intro hpnone
        exact False.elim (hpnone (Finset.mem_univ p))
    change f S + coord p S = c +
      ∑ q : LinFlat (ZMod 2) V 1, (coeff q + if q = p then 1 else 0) * coord q S
    rw [heq S]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    dsimp [coord, Function.comp_def]
    rw [hsum]
    ring

/-- The set of isotropic `k`-spaces where `f = 1`; its size decreases along the first
reduction. -/
def polarOneSupport [Fintype V] {Q : QuadraticForm (ZMod 2) V} {k : ℕ}
    (f : IsotropicSpace Q k → ℝ) : Finset (IsotropicSpace Q k) :=
  Finset.univ.filter (fun S => f S = 1)

/-- The set of isotropic `k`-spaces where `f = 0`; its size decreases along the second
reduction. -/
def polarZeroSupport [Fintype V] {Q : QuadraticForm (ZMod 2) V} {k : ℕ}
    (f : IsotropicSpace Q k → ℝ) : Finset (IsotropicSpace Q k) :=
  Finset.univ.filter (fun S => f S = 0)

/-- The first reduction strictly decreases the size of the one-set.  The maximal flat `A` supplies
a `k`-flat through `p`, so the inclusion of one-sets is proper. -/
theorem polar_and_point_compl_support_lt [Fintype V] {n k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (p : LinFlat (ZMod 2) V 1)
    (A : MaximalIsotropicThroughPoint Q p n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (f : IsotropicSpace Q k → ℝ)
    (hp : ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 1) :
    (polarOneSupport (fun S => f S -
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat (Q := Q) (k := k) S))).card <
      (polarOneSupport f).card := by
  classical
  let B : LinFlat (ZMod 2) V (k + (n - k)) := {
    carrier := A.1.carrier
    finrank_eq := by rw [A.1.finrank_eq]; omega
  }
  have hpB : p.carrier ≤ B.carrier := by simpa [B] using A.2.2
  obtain ⟨C, hpC, hCB⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
    (K := ZMod 2) (V := V) p B hpB (by omega)
  have hCA : C.carrier ≤ A.1.carrier := by simpa [B] using hCB
  have hCiso : IsIsotropicSubmodule Q C.carrier :=
    isIsotropicSubmodule_mono A.2.1 hCA
  let S₀ : IsotropicSpace Q k := ⟨C, hCiso⟩
  let sOld := polarOneSupport f
  let sNew := polarOneSupport (fun S => f S -
    Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat (Q := Q) (k := k) S))
  have hsub : sNew ⊆ sOld := by
    intro S hS
    have hS' := Finset.mem_filter.mp hS
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ S, ?_⟩
    by_cases hinc : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier
    · have hfp := hp S hinc
      have hnew := hS'.2
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hinc, hfp] at hnew
    · have hnew := hS'.2
      simpa [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hinc] using hnew
  have hSold : S₀ ∈ sOld := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ S₀, ?_⟩
    exact hp S₀ (by simpa [S₀, toLinFlat] using hpC)
  have hSnew : S₀ ∉ sNew := by
    intro hS
    have hS' := Finset.mem_filter.mp hS
    have hinc : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S₀).carrier := by
      simpa [S₀, toLinFlat] using hpC
    have hfp := hp S₀ hinc
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hinc, hfp] at hS'
  have hne : sNew ≠ sOld := by
    intro heq
    have := congrArg (fun s => S₀ ∈ s) heq
    exact hSnew (this ▸ hSold)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

/-- The second reduction strictly decreases the size of the zero-set. -/
theorem polar_or_point_zero_support_lt [Fintype V] {n k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (p : LinFlat (ZMod 2) V 1)
    (A : MaximalIsotropicThroughPoint Q p n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (f : IsotropicSpace Q k → ℝ)
    (hp : ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 0) :
    (polarZeroSupport (fun S => f S +
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat (Q := Q) (k := k) S))).card <
      (polarZeroSupport f).card := by
  classical
  let B : LinFlat (ZMod 2) V (k + (n - k)) := {
    carrier := A.1.carrier
    finrank_eq := by rw [A.1.finrank_eq]; omega
  }
  have hpB : p.carrier ≤ B.carrier := by simpa [B] using A.2.2
  obtain ⟨C, hpC, hCB⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_of_le
    (K := ZMod 2) (V := V) p B hpB (by omega)
  have hCA : C.carrier ≤ A.1.carrier := by simpa [B] using hCB
  have hCiso : IsIsotropicSubmodule Q C.carrier :=
    isIsotropicSubmodule_mono A.2.1 hCA
  let S₀ : IsotropicSpace Q k := ⟨C, hCiso⟩
  let sOld := polarZeroSupport f
  let sNew := polarZeroSupport (fun S => f S +
    Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat (Q := Q) (k := k) S))
  have hsub : sNew ⊆ sOld := by
    intro S hS
    have hS' := Finset.mem_filter.mp hS
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ S, ?_⟩
    by_cases hinc : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier
    · have hfp := hp S hinc
      have hnew := hS'.2
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hinc, hfp] at hnew
    · have hnew := hS'.2
      simpa [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hinc] using hnew
  have hSold : S₀ ∈ sOld := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ S₀, ?_⟩
    exact hp S₀ (by simpa [S₀, toLinFlat] using hpC)
  have hSnew : S₀ ∉ sNew := by
    intro hS
    have hS' := Finset.mem_filter.mp hS
    have hinc : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S₀).carrier := by
      simpa [S₀, toLinFlat] using hpC
    have hfp := hp S₀ hinc
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hinc, hfp] at hS'
  have hne : sNew ≠ sOld := by
    intro heq
    have := congrArg (fun s => S₀ ∈ s) heq
    exact hSnew (this ▸ hSold)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

/-- A section witnessing that the first reduction can use point `p`. -/
def HasPositivePointSection {n k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    {p : LinFlat (ZMod 2) V 1} (A : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ) : Prop :=
  restrictToMaximal A.1 A.2.1 f =
      GrassmannGraph.pointIndicator (LinFlat.belowEquivSubspace A.1 (t := 1) ⟨p, A.2.2⟩) ∨
    ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
      ¬(LinFlat.belowEquivSubspace A.1 (t := 1) ⟨p, A.2.2⟩).carrier ≤ π.carrier ∧
      restrictToMaximal A.1 A.2.1 f = GrassmannGraph.pointOrHyperplaneIndicator
        (LinFlat.belowEquivSubspace A.1 (t := 1) ⟨p, A.2.2⟩) π

/-- The first reduction applies when a maximal isotropic section is `p⁺` or
`p⁺ ∨ π⁺` with `p ∉ π`. -/
def polarPositiveSectionAvailable [Fintype V] {n k : ℕ}
    {Q : QuadraticForm (ZMod 2) V} (f : IsotropicSpace Q k → ℝ) : Prop :=
  ∃ p : LinFlat (ZMod 2) V 1, ∃ A : MaximalIsotropicThroughPoint Q p n,
    HasPositivePointSection A f

/-- The second reduction applies to `f`: the first reduction applies to `1 - f`. -/
def polarNegativeSectionAvailable [Fintype V] {n k : ℕ}
    {Q : QuadraticForm (ZMod 2) V} (f : IsotropicSpace Q k → ℝ) : Prop :=
  polarPositiveSectionAvailable (n := n) (fun S => 1 - f S)

/-- After adding `p⁺`, no maximal flat through `p` carries a section `q⁺` with `q ≠ p`: a common
`k`-flat containing `p` and avoiding `q` contradicts Booleanity. -/
theorem polar_or_point_distinct_not_point [Fintype V] {n k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V)
    (p : LinFlat (ZMod 2) V 1)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (B : MaximalIsotropicThroughPoint Q p n) :
    ¬ (∃ q : LinFlat (ZMod 2) B.1.carrier 1,
      q ≠ (LinFlat.belowEquivSubspace B.1 (t := 1))
        (show B.1.Below 1 from ⟨p, B.2.2⟩) ∧
      (restrictToMaximal B.1 B.2.1
          (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
            (toLinFlat (Q := Q) (k := k) S)) = Grassmann.DegreeOne.GrassmannGraph.pointIndicator q)) := by
  classical
  intro hnew
  rcases hnew with ⟨q, hqne, hqeq⟩
  let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B.1 (t := k)
  let pB := e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩)
  let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
  have hq'B : q'.carrier ≤ B.1.carrier := (e₁.symm q).2
  have hpq' : p ≠ q' := by
    intro hpq
    apply hqne
    have hpqinv : e₁.symm q =
        (show B.1.Below 1 from ⟨p, B.2.2⟩) := by
      apply Subtype.ext
      exact hpq.symm
    calc
      q = e₁ (e₁.symm q) := (e₁.apply_symm_apply q).symm
      _ = e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩) := by rw [hpqinv]
      _ = pB := rfl
  have hklt : k < n := by
    have hk_le_n : k ≤ n := by omega
    omega
  obtain ⟨R, hRB, hpR, hqR⟩ :=
    exists_subflat_below_contains_avoiding_point B.1 p q'
      B.2.2 hq'B hpq' (by omega) hklt
  let LR : B.1.Below k := ⟨R, hRB⟩
  have hptrans := belowPointIndicator (A := B.1) (eₖ LR) pB
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hptrans
  have hRback := eₖ.symm_apply_apply LR
  have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
    (congrArg Subtype.val hRback)
  have hpBback := e₁.symm_apply_apply
    (show B.1.Below 1 from ⟨p, B.2.2⟩)
  have hpBcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
    (congrArg Subtype.val hpBback)
  rw [hRcar, hpBcar] at hptrans
  have hqtrans : Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator q' R := by
    have hInd := belowPointIndicator (A := B.1) (eₖ LR) q
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
    rw [hRcar] at hInd
    exact hInd.symm
  have hpBone : Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) = 1 := by
    have hif : (if pB.carrier ≤ (eₖ LR).carrier then (1 : ℝ) else 0) = 1 := by
      rw [← hptrans]
      have hpLR : p.carrier ≤ LR.1.carrier := by simpa [LR] using hpR
      simp [hpLR]
    simpa [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] using hif
  have hqBzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) = 0 := by
    rw [hqtrans]
    have hqLR : ¬q'.carrier ≤ R.carrier := by simpa [LR] using hqR
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqLR]
  have hneweval := congrFun hqeq (eₖ LR)
  let SR : IsotropicSpace Q k :=
    ⟨R, isIsotropicSubmodule_mono B.2.1 hRB⟩
  have hRrestrict : maximalFlatRestriction B.1 B.2.1 (eₖ LR) = SR := by
    apply Subtype.ext
    apply LinFlat.ext
    change (eₖ.symm (eₖ LR)).1.carrier = R.carrier
    simpa [LR] using hRcar
  have hpointambient : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat SR) = 1 := by
    change Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 1
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR]
  change f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) +
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k)
          (maximalFlatRestriction B.1 B.2.1 (eₖ LR))) =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator q (eₖ LR) at hneweval
  rw [hRrestrict, hpointambient, hqBzero] at hneweval
  obtain ⟨hbool, _c, _coeff, _heq⟩ := hf
  have hboolR := hbool SR
  rcases hboolR with h0 | h1 <;> linarith

/-- If every restriction of `f` to a maximal isotropic flat is constant, `f` is constant:
adjacent maximal flats have equal constants by the overlap law, and the graph of maximal flats is
connected. -/
theorem polar_all_maximal_constants_agree [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 1 ≤ k) (hkn : 1 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n)
    (f : IsotropicSpace Q k → ℝ)
    (hconst : ∀ (A : LinFlat (ZMod 2) V n)
      (hA : IsIsotropicSubmodule Q A.carrier),
      restrictToMaximal A hA f = (fun _ => (1 : ℝ)) ∨
        restrictToMaximal A hA f = (fun _ => (0 : ℝ))) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ S : IsotropicSpace Q k, f S = c := by
  classical
  obtain ⟨A₀, hA₀⟩ := hQ.2
  have hconst_transport : ∀ {A B : MaximalIsotropic Q n}
      (w : FiniteGraph.Walk
        (fun X Y : MaximalIsotropic Q n => LinFlat.Adjacent X.1 Y.1) A B),
      (restrictToMaximal A.1 A.2 f = (fun _ => (1 : ℝ)) →
        restrictToMaximal B.1 B.2 f = (fun _ => (1 : ℝ))) := by
    intro A B w
    induction w with
    | nil A => exact id
    | cons hXY rest ih =>
        rename_i A B C
        intro hAone
        apply ih
        rcases hconst B.1 B.2 with hBone | hBzero
        · exact hBone
        · let H : LinFlat (ZMod 2) V (n - 1) :=
            LinFlat.infPredFlat A.1 B.1 hXY
          have hAH : H.carrier ≤ A.1.carrier :=
            LinFlat.infPredFlat_le_left A.1 B.1 hXY
          have hBH : H.carrier ≤ B.1.carrier :=
            LinFlat.infPredFlat_le_right A.1 B.1 hXY
          exact (maximal_restrictions_not_opposite_constants H A.1 B.1 A.2 B.2
            hAH hBH f hAone hBzero hk hkn).elim
  have hconst_zero_transport : ∀ {A B : MaximalIsotropic Q n}
      (w : FiniteGraph.Walk
        (fun X Y : MaximalIsotropic Q n => LinFlat.Adjacent X.1 Y.1) A B),
      (restrictToMaximal A.1 A.2 f = (fun _ => (0 : ℝ)) →
        restrictToMaximal B.1 B.2 f = (fun _ => (0 : ℝ))) := by
    intro A B w
    induction w with
    | nil A => exact id
    | cons hXY rest ih =>
        rename_i A B C
        intro hAzero
        apply ih
        rcases hconst B.1 B.2 with hBone | hBzero
        · let H : LinFlat (ZMod 2) V (n - 1) :=
            LinFlat.infPredFlat A.1 B.1 hXY
          have hAH : H.carrier ≤ A.1.carrier :=
            LinFlat.infPredFlat_le_left A.1 B.1 hXY
          have hBH : H.carrier ≤ B.1.carrier :=
            LinFlat.infPredFlat_le_right A.1 B.1 hXY
          exact (maximal_restrictions_not_opposite_constants H B.1 A.1 B.2 A.2
            hBH hAH f hBone hAzero hk hkn).elim
        · exact hBzero
  let A₀' : MaximalIsotropic Q n := ⟨A₀, hA₀⟩
  rcases hconst A₀ hA₀ with hAone | hAzero
  · refine ⟨1, Or.inr rfl, ?_⟩
    intro S
    obtain ⟨A, hA, hSA⟩ := exists_maximal_isotropic_containing hV Q hQ S.1 S.2
    let A' : MaximalIsotropic Q n := ⟨A, hA⟩
    have hwalk := maximal_isotropic_subtype_walk_connected hV Q hQ (by omega) A₀' A'
    have hAone' := hconst_transport hwalk hAone
    let LA : A.Below k := ⟨S.1, hSA⟩
    have heval := congrFun hAone' ((LinFlat.belowEquivSubspace A (t := k)) LA)
    change f (maximalFlatRestriction A A'.2
      ((LinFlat.belowEquivSubspace A (t := k)) LA)) = 1 at heval
    have hback := (LinFlat.belowEquivSubspace A (t := k)).symm_apply_apply LA
    have hcar := congrArg (fun z : A.Below k => z.1.carrier) hback
    have hrestrict : maximalFlatRestriction A A'.2
        ((LinFlat.belowEquivSubspace A (t := k)) LA) = S := by
      apply Subtype.ext
      apply LinFlat.ext
      change ((LinFlat.belowEquivSubspace A (t := k)).symm
          ((LinFlat.belowEquivSubspace A (t := k)) LA)).1.carrier = S.1.carrier
      simpa [LA] using hcar
    rw [hrestrict] at heval
    exact heval
  · refine ⟨0, Or.inl rfl, ?_⟩
    intro S
    obtain ⟨A, hA, hSA⟩ := exists_maximal_isotropic_containing hV Q hQ S.1 S.2
    let A' : MaximalIsotropic Q n := ⟨A, hA⟩
    have hwalk := maximal_isotropic_subtype_walk_connected hV Q hQ (by omega) A₀' A'
    have hAzero' := hconst_zero_transport hwalk hAzero
    let LA : A.Below k := ⟨S.1, hSA⟩
    have heval := congrFun hAzero' ((LinFlat.belowEquivSubspace A (t := k)) LA)
    change f (maximalFlatRestriction A A'.2
      ((LinFlat.belowEquivSubspace A (t := k)) LA)) = 0 at heval
    have hback := (LinFlat.belowEquivSubspace A (t := k)).symm_apply_apply LA
    have hcar := congrArg (fun z : A.Below k => z.1.carrier) hback
    have hrestrict : maximalFlatRestriction A A'.2
        ((LinFlat.belowEquivSubspace A (t := k)) LA) = S := by
      apply Subtype.ext
      apply LinFlat.ext
      change ((LinFlat.belowEquivSubspace A (t := k)).symm
          ((LinFlat.belowEquivSubspace A (t := k)) LA)).1.carrier = S.1.carrier
      simpa [LA] using hcar
    rw [hrestrict] at heval
    exact heval

/-- `f` is a disjoint union of Grassmann-induced Boolean degree-1 functions: there is a finite
family of ambient Boolean degree-1 functions whose restrictions to the polar domain are pairwise
disjoint and whose pointwise OR is `f`.  This is the conclusion of Theorem 1.5 of the paper,
which is false in general (see the section "The correct classification" below); disjointness is
recorded on isotropic `k`-spaces, since the ambient functions are only used through those
restrictions. -/
def IsUnionOfGrassmannInduced [Fintype V] {Q : QuadraticForm (ZMod 2) V} {k : ℕ}
    (f : IsotropicSpace Q k → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → LinFlat (ZMod 2) V k → ℝ),
    (∀ i, IsBooleanDegreeOne (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (g i)) ∧
    (∀ i j, i ≠ j → ∀ S : IsotropicSpace Q k,
      ¬(g i (toLinFlat S) = 1 ∧ g j (toLinFlat S) = 1)) ∧
    ∀ S : IsotropicSpace Q k, f S = if ∃ i, g i (toLinFlat S) = 1 then 1 else 0

/-- Reversing the first reduction adds one ambient point indicator to a disjoint family: the
`none` index of `Option ι` is `p⁺`, and the family for the reduced function occupies the
`some` indices. -/
theorem isUnionOfGrassmannInduced_polar_and_point_compl [Fintype V] {k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (f : IsotropicSpace Q k → ℝ)
    (p : LinFlat (ZMod 2) V 1)
    (hp : ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 1)
    (hred : IsUnionOfGrassmannInduced
      (fun S => f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S))) :
    IsUnionOfGrassmannInduced f := by
  classical
  rcases hred with ⟨ι, _inst, g, hg, hdisj, heq⟩
  let g' : Option ι → LinFlat (ZMod 2) V k → ℝ := fun oi =>
    match oi with
    | none => Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
    | some i => g i
  have hpoint : IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k))
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator p) := by
    apply isBooleanDegreeOne_coordIndicator
    intro S
    by_cases hS : p.carrier ≤ S.carrier
    · right
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hS]
    · left
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hS]
  refine ⟨Option ι, inferInstance, g', ?_, ?_, ?_⟩
  · intro oi
    cases oi with
    | none => exact hpoint
    | some i => exact hg i
  · intro oi oj hne S hboth
    cases oi with
    | none =>
        cases oj with
        | none => exact hne rfl
        | some j =>
            have hpS : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier := by
              simpa [g', Grassmann.DegreeOne.GrassmannGraph.pointIndicator] using hboth.1
            have hredzero : f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                (toLinFlat (Q := Q) (k := k) S) = 0 := by
              simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS, hp S hpS]
            have hredone : f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                (toLinFlat (Q := Q) (k := k) S) = 1 := by
              have hred := heq S
              change f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                  (toLinFlat (Q := Q) (k := k) S) =
                if ∃ i, g i (toLinFlat S) = 1 then 1 else 0 at hred
              rw [hred, ite_eq_left]
              exact ⟨j, hboth.2⟩
            linarith
    | some i =>
        cases oj with
        | none =>
            have hpS : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier := by
              simpa [g', Grassmann.DegreeOne.GrassmannGraph.pointIndicator] using hboth.2
            have hredzero : f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                (toLinFlat (Q := Q) (k := k) S) = 0 := by
              simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS, hp S hpS]
            have hredone : f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                (toLinFlat (Q := Q) (k := k) S) = 1 := by
              have hred := heq S
              change f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                  (toLinFlat (Q := Q) (k := k) S) =
                if ∃ i, g i (toLinFlat S) = 1 then 1 else 0 at hred
              rw [hred, ite_eq_left]
              exact ⟨i, hboth.1⟩
            linarith
        | some j =>
            apply hdisj i j
            · intro hij
              apply hne
              simp [hij]
            · exact ⟨hboth.1, hboth.2⟩
  · intro S
    by_cases hpS : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier
    · have hnone : g' none (toLinFlat (Q := Q) (k := k) S) = 1 := by
        simp [g', Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS]
      have hex : ∃ oi, g' oi (toLinFlat (Q := Q) (k := k) S) = 1 :=
        ⟨none, hnone⟩
      rw [hp S hpS, ite_eq_left hex]
    · have hpeval : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k) S) = 0 := by
        simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS]
      have hredS : f S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k) S) =
          if ∃ i, g i (toLinFlat (Q := Q) (k := k) S) = 1 then 1 else 0 :=
        heq S
      have hfS : f S =
          if ∃ i, g i (toLinFlat (Q := Q) (k := k) S) = 1 then 1 else 0 := by
        simpa [hpeval] using hredS
      have hopt : (∃ oi, g' oi (toLinFlat (Q := Q) (k := k) S) = 1) ↔
          ∃ i, g i (toLinFlat (Q := Q) (k := k) S) = 1 := by
        constructor
        · rintro ⟨oi, hoi⟩
          cases oi with
          | none => simp [g', Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS] at hoi
          | some i => exact ⟨i, hoi⟩
        · rintro ⟨i, hi⟩
          exact ⟨some i, hi⟩
      rw [hfS, if_congr hopt rfl rfl]

/-- Reversing the second reduction on a disjoint family: a member `g i₀` with `g i₀ = p⁺ + r`, where
`r` is Boolean degree 1 and vanishes on the isotropic `k`-spaces through `p`, is replaced by
`r`. -/
theorem isUnionOfGrassmannInduced_polar_or_point_remove_branch [Fintype V] {k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (f : IsotropicSpace Q k → ℝ)
    (p : LinFlat (ZMod 2) V 1)
    (hp : ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 0)
    {ι : Type} [Fintype ι]
    (g : ι → LinFlat (ZMod 2) V k → ℝ)
    (hg : ∀ i, IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (g i))
    (hdisj : ∀ i j, i ≠ j → ∀ S : IsotropicSpace Q k,
      ¬(g i (toLinFlat S) = 1 ∧ g j (toLinFlat S) = 1))
    (heq : ∀ S : IsotropicSpace Q k,
      f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat S) =
        if ∃ i, g i (toLinFlat S) = 1 then 1 else 0)
    (i₀ : ι)
    (r : LinFlat (ZMod 2) V k → ℝ)
    (hr : IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) r)
    (hrel : ∀ T : LinFlat (ZMod 2) V k,
      g i₀ T = Grassmann.DegreeOne.GrassmannGraph.pointIndicator p T + r T)
    (hrzero : ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier →
        r (toLinFlat (Q := Q) (k := k) S) = 0) :
    IsUnionOfGrassmannInduced f := by
  classical
  let g' : ι → LinFlat (ZMod 2) V k → ℝ := fun j =>
    if j = i₀ then r else g j
  have hg' : ∀ j, IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (g' j) := by
    intro j
    by_cases hji : j = i₀
    · simpa [g', hji] using hr
    · simpa [g', hji] using hg j
  have hreplace_old : ∀ S : IsotropicSpace Q k,
      ¬p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier →
      r (toLinFlat (Q := Q) (k := k) S) = 1 →
      g i₀ (toLinFlat (Q := Q) (k := k) S) = 1 := by
    intro S hpS hS
    have hpointzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S) = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS]
    have h := hrel (toLinFlat (Q := Q) (k := k) S)
    rw [hpointzero, zero_add, hS] at h
    exact h
  have hdisj' : ∀ j l, j ≠ l → ∀ S : IsotropicSpace Q k,
      ¬(g' j (toLinFlat S) = 1 ∧ g' l (toLinFlat S) = 1) := by
    intro j l hne S hboth
    by_cases hj : j = i₀
    · subst j
      by_cases hl : l = i₀
      · exact hne hl.symm
      · have hrl : r (toLinFlat (Q := Q) (k := k) S) = 1 := by
          simpa [g', hl] using hboth.1
        have hnotp : ¬p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier := by
          intro hpS
          have hz := hrzero S hpS
          linarith
        have hold := hreplace_old S hnotp hrl
        apply hdisj i₀ l (Ne.symm hl) S
        exact ⟨hold, by simpa [g', hl] using hboth.2⟩
    · by_cases hl : l = i₀
      · subst l
        have hrj : r (toLinFlat (Q := Q) (k := k) S) = 1 := by
          simpa [g', hj] using hboth.2
        have hnotp : ¬p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier := by
          intro hpS
          have hz := hrzero S hpS
          linarith
        have hold := hreplace_old S hnotp hrj
        apply hdisj j i₀ hj S
        exact ⟨by simpa [g', hj] using hboth.1, hold⟩
      · apply hdisj j l hne S
        exact ⟨by simpa [g', hj] using hboth.1,
          by simpa [g', hl] using hboth.2⟩
  refine ⟨ι, inferInstance, g', hg', hdisj', ?_⟩
  intro S
  by_cases hpS : p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier
  · have hold : g i₀ (toLinFlat (Q := Q) (k := k) S) = 1 := by
      rw [hrel, hrzero S hpS]
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS]
    have hrzeroS : r (toLinFlat (Q := Q) (k := k) S) = 0 := hrzero S hpS
    have hnone : ¬∃ j, g' j (toLinFlat (Q := Q) (k := k) S) = 1 := by
      rintro ⟨j, hj⟩
      by_cases hji : j = i₀
      · subst j
        simp [g', hrzeroS] at hj
      · have hjold : g j (toLinFlat (Q := Q) (k := k) S) = 1 := by
          simpa [g', hji] using hj
        exact (hdisj i₀ j (Ne.symm hji) S ⟨hold, hjold⟩).elim
    rw [hp S hpS]
    simp [g', hnone]
  · have hpointzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S) = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS]
    have hex : (∃ j, g j (toLinFlat (Q := Q) (k := k) S) = 1) ↔
        ∃ j, g' j (toLinFlat (Q := Q) (k := k) S) = 1 := by
      constructor
      · rintro ⟨j, hj⟩
        by_cases hji : j = i₀
        · subst j
          have hrone : r (toLinFlat (Q := Q) (k := k) S) = 1 := by
            have h := hrel (toLinFlat (Q := Q) (k := k) S)
            rw [hpointzero, zero_add] at h
            linarith
          exact ⟨i₀, by simp [g', hrone]⟩
        · exact ⟨j, by simpa [g', hji] using hj⟩
      · rintro ⟨j, hj⟩
        by_cases hji : j = i₀
        · subst j
          have h := hrel (toLinFlat (Q := Q) (k := k) S)
          rw [hpointzero, zero_add] at h
          have hrone : r (toLinFlat (Q := Q) (k := k) S) = 1 := by
            simpa [g'] using hj
          exact ⟨i₀, by linarith⟩
        · exact ⟨j, by simpa [g', hji] using hj⟩
    have hredS := heq S
    rw [hpointzero, add_zero] at hredS
    rw [hredS, if_congr hex rfl rfl]

/-- A complementary pair `u`, `1 - u` in a disjoint family can be merged into the constant-one
member. -/
theorem isUnionOfGrassmannInduced_merge_complementary_branches [Fintype V] {k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (G : IsotropicSpace Q k → ℝ)
    {ι : Type} [Fintype ι]
    (g : ι → LinFlat (ZMod 2) V k → ℝ)
    (hg : ∀ i, IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (g i))
    (hdisj : ∀ i j, i ≠ j → ∀ S : IsotropicSpace Q k,
      ¬(g i (toLinFlat S) = 1 ∧ g j (toLinFlat S) = 1))
    (heq : ∀ S : IsotropicSpace Q k,
      G S = if ∃ i, g i (toLinFlat S) = 1 then 1 else 0)
    (i₀ j₀ : ι)
    (hcomp : ∀ T : LinFlat (ZMod 2) V k,
      g j₀ T = 1 - g i₀ T) :
    IsUnionOfGrassmannInduced G := by
  classical
  let ι' := Option {l : ι // l ≠ i₀ ∧ l ≠ j₀}
  let g' : ι' → LinFlat (ZMod 2) V k → ℝ := fun o =>
    match o with
    | none => fun _ => 1
    | some l => g l.1
  have hconst : IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (fun _ => (1 : ℝ)) :=
    isBooleanDegreeOne_const (coord := Grassmann.DegreeOne.GrassmannGraph.pointIndicator
      (K := ZMod 2) (V := V) (k := k)) (by right; rfl)
  have hg' : ∀ o, IsBooleanDegreeOne
      (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (g' o) := by
    intro o
    cases o with
    | none => exact hconst
    | some l => exact hg l.1
  have hpair_active : ∀ S : IsotropicSpace Q k,
      g i₀ (toLinFlat (Q := Q) (k := k) S) = 1 ∨
      g j₀ (toLinFlat (Q := Q) (k := k) S) = 1 := by
    intro S
    rcases isBoolean_of_isBooleanDegreeOne (hg i₀)
      (toLinFlat (Q := Q) (k := k) S) with hi | hi
    · right
      rw [hcomp]
      rw [hi]
      norm_num
    · exact Or.inl hi
  have hdisj' : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ S : IsotropicSpace Q k,
      ¬(g' o₁ (toLinFlat S) = 1 ∧ g' o₂ (toLinFlat S) = 1) := by
    intro o₁ o₂ hne S hboth
    cases o₁ with
    | none =>
        cases o₂ with
        | none => exact hne rfl
        | some l =>
            rcases hpair_active S with hi | hj
            · exact (hdisj i₀ l.1 (by
                intro hEq
                exact l.2.1 hEq.symm) S ⟨hi, hboth.2⟩).elim
            · exact (hdisj j₀ l.1 (by
                intro hEq
                exact l.2.2 hEq.symm) S ⟨hj, hboth.2⟩).elim
    | some l =>
        cases o₂ with
        | none =>
            rcases hpair_active S with hi | hj
            · exact (hdisj l.1 i₀ (by
                intro hEq
                exact l.2.1 hEq) S ⟨hboth.1, hi⟩).elim
            · exact (hdisj l.1 j₀ (by
                intro hEq
                exact l.2.2 hEq) S ⟨hboth.1, hj⟩).elim
        | some m =>
            apply hdisj l.1 m.1
            · intro hEq
              exact hne (congrArg (fun z => some z) (Subtype.ext hEq))
            · exact ⟨hboth.1, hboth.2⟩
  refine ⟨ι', inferInstance, g', hg', hdisj', ?_⟩
  intro S
  have hnone : g' none (toLinFlat (Q := Q) (k := k) S) = 1 := by rfl
  have hold : (if ∃ i, g i (toLinFlat (Q := Q) (k := k) S) = 1 then (1 : ℝ) else 0) = 1 := by
    rw [ite_eq_left]
    rcases hpair_active S with hi | hj
    · exact ⟨i₀, hi⟩
    · exact ⟨j₀, hj⟩
  calc
    G S = (if ∃ i, g i (toLinFlat (Q := Q) (k := k) S) = 1 then 1 else 0) := heq S
    _ = 1 := hold
    _ = (if ∃ o, g' o (toLinFlat (Q := Q) (k := k) S) = 1 then 1 else 0) := by
      rw [ite_eq_left ⟨none, hnone⟩]

/-- A constant function is a disjoint union of ambient-induced functions: `0` by the empty family
and `1` by the single constant member. -/
theorem polar_reduced_constant_endpoint_union [Fintype V] {k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (f : IsotropicSpace Q k → ℝ)
    (hconst : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ S : IsotropicSpace Q k, f S = c) :
    IsUnionOfGrassmannInduced f := by
  classical
  rcases hconst with ⟨c, hc, hfc⟩
  rcases hc with rfl | rfl
  · let g : Empty → LinFlat (ZMod 2) V k → ℝ := fun i => nomatch i
    refine ⟨Empty, inferInstance, g, ?_, ?_, ?_⟩
    · intro i
      exact nomatch i
    · intro i
      exact nomatch i
    · intro S
      rw [hfc]
      simp
  · let g : Unit → LinFlat (ZMod 2) V k → ℝ := fun _ _ => 1
    have hg : IsBooleanDegreeOne
        (Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (g ()) := by
      simpa [g] using (isBooleanDegreeOne_const
        (coord := Grassmann.DegreeOne.GrassmannGraph.pointIndicator (K := ZMod 2) (V := V) (k := k)) (Or.inr rfl))
    refine ⟨Unit, inferInstance, g, ?_, ?_, ?_⟩
    · intro i
      simpa [g] using hg
    · intro i j hne S hboth
      exact (hne (Subsingleton.elim _ _)).elim
    · intro S
      rw [hfc]
      simp [g]

/-! ### The correct classification

The introduction of the paper (Theorem 1.5) claims that every Boolean degree-1 function on
`k`-spaces of `O⁺(2n,2)` (`k, n - k ≥ 2`) is a *disjoint union of functions induced by Boolean
degree-1 functions of the ambient Grassmann graph*.  That statement is false, even with `f`
replaced by `f` or `1 - f` (`Grassmann/DegreeOne/ERRATA.md` E114), so it is not stated here.

*Counterexample* (`n = 4`, `k = 2`, `V = 𝔽₂⁸`, `Q = x₀x₁ + x₂x₃ + x₄x₅ + x₆x₇`).  For an
isotropic point `p`, put `π = p^⊥`.  Every isotropic `S ∋ p` lies in `π`, so on isotropic
`k`-spaces `π⁺ - p⁺ = π⁺ ∧ p⁻` is `0/1`-valued, hence Boolean degree 1 (the paper itself remarks on
this just before Conjecture 5.1).  By the (binary, `n = 8 ≥ 5`) Grassmann classification, the
ambient Boolean degree-1 functions are exactly the eight trivial forms
`1, 0, a^±, ρ^±, (a ∨ ρ)^±`, and an exhaustive computer check over all of them shows that *none*
is a nonzero function lying below `π⁺ ∧ p⁻` on the isotropic lines: so `π⁺ ∧ p⁻` is not even a
(non-disjoint) union of ambient-induced functions.  Adding two further pairwise non-collinear
isotropic points `p₂, p₃` gives `(π⁺ ∧ p⁻) ∨ p₂⁺ ∨ p₃⁺`, for which neither `f` nor `1 - f` is
such a union, so the statement is false even up to complementation.  (`1 - (u⁺ ∨ v⁺)` for
non-collinear `u, v` is another instance: not a disjoint union, although its complement is.)

The true theorem is the paper's Theorem 5.2: `f` or `1 - f` is one of the five forms (a)–(e),
whose last form `(π⁺ ∧ p₁⁻) ∨ ⋁_{i>1} pᵢ⁺` with `π = p₁^⊥` is *not* ambient-induced.  This is
also why reversing the second reduction (`f = g - p⁺`) cannot be carried out in the language of
ambient-induced unions: removing `p⁺` from a member `π⁺` with `p ∈ π = p^⊥` leaves
`π⁺ ∧ p⁻`. -/

/-- Two points of the ambient space are *perpendicular* (collinear in the polar space when both
are isotropic) if the polar form of `Q` vanishes between them. -/
def PolarPerp (Q : QuadraticForm (ZMod 2) V) (p q : LinFlat (ZMod 2) V 1) : Prop :=
  ∀ x ∈ p.carrier, ∀ y ∈ q.carrier, Q.polarBilin x y = 0

/-- A finite set of pairwise non-collinear isotropic points of the polar space. -/
def IsPairwiseNoncollinearPoints (Q : QuadraticForm (ZMod 2) V)
    (P : Finset (LinFlat (ZMod 2) V 1)) : Prop :=
  (∀ p ∈ P, IsIsotropicSubmodule Q p.carrier) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ PolarPerp Q p q

/-- **The trivial Boolean degree-1 forms on isotropic `k`-spaces** (Theorem 5.2 of the paper,
items (a)-(e), positive orientation).  Here `n` is the rank, so a hyperplane of the ambient space
is a `(2n-1)`-flat, and `S ≤ p^⊥` is expressed directly through the polar form.

* (a) `1`; (b) `π⁺`; (c) `⋁ pᵢ⁺`; (d) `π⁺ ∨ ⋁ pᵢ⁺` with `pᵢ ∉ π`;
* (e) `(π⁺ ∧ p₁⁻) ∨ ⋁_{i>1} pᵢ⁺` with `π = p₁^⊥` the degenerate hyperplane of `p₁`.

In (c)-(e) the points are pairwise non-collinear isotropic points. -/
def IsPolarTrivialForm (Q : QuadraticForm (ZMod 2) V) (n k : ℕ)
    (f : IsotropicSpace Q k → ℝ) : Prop :=
  (∀ S, f S = 1) ∨
  (∃ π : LinFlat (ZMod 2) V (2 * n - 1),
    ∀ S, f S = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π (toLinFlat (Q := Q) (k := k) S)) ∨
  (∃ P : Finset (LinFlat (ZMod 2) V 1), IsPairwiseNoncollinearPoints Q P ∧
    ∀ S, f S = if ∃ p ∈ P, p.carrier ≤ S.1.carrier then 1 else 0) ∨
  (∃ (π : LinFlat (ZMod 2) V (2 * n - 1)) (P : Finset (LinFlat (ZMod 2) V 1)),
    IsPairwiseNoncollinearPoints Q P ∧ (∀ p ∈ P, ¬ p.carrier ≤ π.carrier) ∧
    ∀ S, f S = if S.1.carrier ≤ π.carrier ∨ ∃ p ∈ P, p.carrier ≤ S.1.carrier then 1 else 0) ∨
  (∃ (p₁ : LinFlat (ZMod 2) V 1) (P : Finset (LinFlat (ZMod 2) V 1)),
    p₁ ∉ P ∧ IsPairwiseNoncollinearPoints Q (insert p₁ P) ∧
    ∀ S, f S = if ((∀ x ∈ S.1.carrier, ∀ y ∈ p₁.carrier, Q.polarBilin x y = 0) ∧
        ¬ p₁.carrier ≤ S.1.carrier) ∨ ∃ p ∈ P, p.carrier ≤ S.1.carrier then 1 else 0)

/-- Constant functions are trivial forms up to complement: `1` is form (a), and `0` is the
complement of form (a). -/
theorem isPolarTrivialForm_or_compl_of_const {n k : ℕ}
    {Q : QuadraticForm (ZMod 2) V}
    (f : IsotropicSpace Q k → ℝ)
    (hconst : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ S : IsotropicSpace Q k, f S = c) :
    IsPolarTrivialForm Q n k f ∨ IsPolarTrivialForm Q n k (fun S => 1 - f S) := by
  rcases hconst with ⟨c, hc, hfc⟩
  rcases hc with rfl | rfl
  · right
    left
    intro S
    show 1 - f S = 1
    rw [hfc]
    norm_num
  · left
    left
    intro S
    rw [hfc]


end

end Polar

end Grassmann.DegreeOne
