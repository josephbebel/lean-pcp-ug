import UniqueGames.ConstantRegime.MixedGrassmann.QuotientPatchKernelF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.PatchDualF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairF2
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Right quotient-patch dual-image distribution

This file isolates the right-side quotient-patch geometry needed by the concrete mixed-Grassmann
sampler route.  Uniform binary quotient patches are surjective row matrices together with an
independent affine shift, and the dual image depends only on the row matrix.  We also record the
exact finite disintegration of quotient patches by their dual image.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

namespace AffineProjectionQuotientEdge
open Boolean

local instance instFactNatPrimeTwo_rightUniformQuotientGrassmann :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_rightUniformQuotientGrassmann : NeZero 2 :=
  ⟨by decide⟩

local instance instAddCommGroupAffineLabelRightUniformQuotientGrassmann (m : ℕ) :
    AddCommGroup (AffineLabelSpace 2 m) :=
  Module.addCommMonoidToAddCommGroup F2

local instance instAddCommGroupSmallLabelRightUniformQuotientGrassmann (r : ℕ) :
    AddCommGroup (SmallLabelSpace 2 r) :=
  Module.addCommMonoidToAddCommGroup F2

/--
Recover a primal linear map from a proposed dual map.

For finite-dimensional vector spaces this is inverse to `LinearMap.dualMap`; it is useful for
turning an injective dual parametrization of a quotient-patch dual image back into a surjective
quotient map.
-/
def linearMapOfDualMap {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.IsReflexive K V]
    [AddCommGroup W] [Module K W] [Module.IsReflexive K W]
    (i : Module.Dual K W →ₗ[K] Module.Dual K V) : V →ₗ[K] W :=
  (Module.evalEquiv K W).symm.toLinearMap.comp
    (i.dualMap.comp (Module.evalEquiv K V).toLinearMap)

@[simp]
theorem linearMapOfDualMap_dualMap {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.IsReflexive K V]
    [AddCommGroup W] [Module K W] [Module.IsReflexive K W]
    (i : Module.Dual K W →ₗ[K] Module.Dual K V) :
    (linearMapOfDualMap i).dualMap = i := by
  ext φ v
  simp [linearMapOfDualMap, LinearMap.dualMap_apply]

/-- An injective dual map recovers a surjective primal map. -/
theorem linearMapOfDualMap_surjective_of_injective {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.IsReflexive K V]
    [AddCommGroup W] [Module K W] [Module.IsReflexive K W]
    {i : Module.Dual K W →ₗ[K] Module.Dual K V}
    (hi : Function.Injective i) :
    Function.Surjective (linearMapOfDualMap i) := by
  rw [← LinearMap.dualMap_injective_iff]
  simpa using hi

/--
Every binary right dual `r`-subspace is the dual image of some surjective linear quotient map.

The construction chooses a linear equivalence from the small dual space onto the target subspace,
includes it into the ambient dual space, and then reflects it back to a primal quotient map via
`linearMapOfDualMap`.
-/
theorem exists_surjectiveLinearMap_dualMap_range_eq_grassmann
    {m r : ℕ}
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    ∃ L : AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r,
      Function.Surjective L ∧
      LinearMap.range L.dualMap =
        (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) := by
  classical
  have hfinrank :
      Module.finrank F2 (Module.Dual F2 (SmallLabelSpace 2 r)) =
        Module.finrank F2
          (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) := by
    rw [Subspace.dual_finrank_eq, W.finrank_eq]
    simp [SmallLabelSpace, F2]
  let : Module.Free F2
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace F2
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
  let e : Module.Dual F2 (SmallLabelSpace 2 r) ≃ₗ[F2]
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
    LinearEquiv.ofFinrankEq
      (Module.Dual F2 (SmallLabelSpace 2 r))
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
      hfinrank
  let i : Module.Dual F2 (SmallLabelSpace 2 r) →ₗ[F2]
      Module.Dual F2 (AffineLabelSpace 2 m) :=
    (Submodule.subtype (W : Submodule F2
      (Module.Dual F2 (AffineLabelSpace 2 m)))).comp e.toLinearMap
  have hi : Function.Injective i := by
    intro φ ψ hφψ
    apply e.injective
    apply Subtype.ext
    exact hφψ
  refine ⟨linearMapOfDualMap i, linearMapOfDualMap_surjective_of_injective hi, ?_⟩
  rw [linearMapOfDualMap_dualMap]
  change LinearMap.range i =
    (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨φ, rfl⟩
    exact (e φ).2
  · intro x hx
    rcases e.surjective ⟨x, hx⟩ with ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    change ((Submodule.subtype
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))).comp e.toLinearMap) φ = x
    exact congrArg Subtype.val hφ

/-- The row matrix of a binary linear quotient map, read off on the standard basis. -/
def linearMapToBinaryMatrixRows {m r : ℕ}
    (L : AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r) :
    BinaryMatrixRows m r :=
  fun j i => L (Pi.single i (1 : F2)) j

@[simp]
theorem binaryMatrixEvalLinear_linearMapToBinaryMatrixRows {m r : ℕ}
    (L : AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r) :
    binaryMatrixEvalLinear (linearMapToBinaryMatrixRows L) = L := by
  classical
  apply LinearMap.pi_ext
  intro i a
  ext j
  calc
    binaryMatrixEvalLinear (linearMapToBinaryMatrixRows L)
        (Pi.single i a : AffineLabelSpace 2 m) j
        = ∑ x : Fin m,
            L (Pi.single x (1 : F2) : AffineLabelSpace 2 m) j *
              (Pi.single i a : AffineLabelSpace 2 m) x := by
          rfl
    _ = L (Pi.single i (1 : F2) : AffineLabelSpace 2 m) j * a := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hx
            simp [Pi.single_eq_of_ne hx]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ i))
    _ = L (Pi.single i a : AffineLabelSpace 2 m) j := by
          have hsingle :
              (a • (Pi.single i (1 : F2) : AffineLabelSpace 2 m)) =
                (Pi.single i a : AffineLabelSpace 2 m) := by
            ext x
            by_cases hx : x = i
            · subst x
              simp
            · simp [Pi.single_eq_of_ne hx]
          rw [← hsingle, map_smul]
          simp [mul_comm]

@[simp]
theorem linearMapToBinaryMatrixRows_binaryMatrixEvalLinear {m r : ℕ}
    (rows : BinaryMatrixRows m r) :
    linearMapToBinaryMatrixRows (binaryMatrixEvalLinear rows) = rows := by
  ext j i
  calc
    linearMapToBinaryMatrixRows (binaryMatrixEvalLinear rows) j i
        = ∑ x : Fin m, rows j x * (Pi.single i (1 : F2) : AffineLabelSpace 2 m) x := by
          rfl
    _ = rows j i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hx
            simp [Pi.single_eq_of_ne hx]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ i))

/-- A surjective binary linear quotient map as surjective row data. -/
def surjectiveBinaryMatrixRowsOfLinearMap {m r : ℕ}
    (L : AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r)
    (hL : Function.Surjective L) :
    SurjectiveBinaryMatrixRows m r where
  val := linearMapToBinaryMatrixRows L
  property := by
    simpa using hL

/-- The dual image of a surjective binary row matrix. -/
def surjectiveBinaryMatrixRowsDualImageF2 {m r : ℕ}
    (rows : SurjectiveBinaryMatrixRows m r) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) r where
  carrier := LinearMap.range (binaryMatrixEvalLinear rows.1).dualMap
  finrank_eq := by
    calc
      Module.finrank F2 (LinearMap.range (binaryMatrixEvalLinear rows.1).dualMap)
          = Module.finrank F2 (LinearMap.range (binaryMatrixEvalLinear rows.1)) := by
            exact LinearMap.finrank_range_dualMap_eq_finrank_range
              (binaryMatrixEvalLinear rows.1)
      _ = Module.finrank F2 (SmallLabelSpace 2 r) := by
            have hrange : LinearMap.range (binaryMatrixEvalLinear rows.1) = ⊤ :=
              LinearMap.range_eq_top.mpr rows.2
            rw [hrange, finrank_top]
      _ = r := by
            simp [SmallLabelSpace, F2]

/-- Every binary right dual `r`-subspace has a nonempty surjective-row fiber. -/
theorem exists_surjectiveBinaryMatrixRows_dualImageF2_eq
    {m r : ℕ}
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    ∃ rows : SurjectiveBinaryMatrixRows m r,
      surjectiveBinaryMatrixRowsDualImageF2 rows = W := by
  rcases exists_surjectiveLinearMap_dualMap_range_eq_grassmann (m := m) (r := r) W with
    ⟨L, hL_surj, hL_range⟩
  refine ⟨surjectiveBinaryMatrixRowsOfLinearMap L hL_surj, ?_⟩
  apply GrassmannAgreement.GrassmannSubspace.ext
  change LinearMap.range (binaryMatrixEvalLinear (linearMapToBinaryMatrixRows L)).dualMap =
    (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
  rw [binaryMatrixEvalLinear_linearMapToBinaryMatrixRows, hL_range]

/-- Surjective binary row matrices with prescribed right dual image. -/
abbrev SurjectiveBinaryMatrixRowsDualImageFiber (m r : ℕ)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :=
  {rows : SurjectiveBinaryMatrixRows m r // surjectiveBinaryMatrixRowsDualImageF2 rows = W}

/--
A row matrix in a prescribed dual-image fiber is the same as a linear equivalence from the small
dual space onto that image.
-/
def surjectiveRowsDualImageFiberToLinearEquiv {m r : ℕ}
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)
    (rows : SurjectiveBinaryMatrixRowsDualImageFiber m r W) :
    Module.Dual F2 (SmallLabelSpace 2 r) ≃ₗ[F2]
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) := by
  classical
  let L : AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r :=
    binaryMatrixEvalLinear rows.1.1
  have hcarrier :
      LinearMap.range L.dualMap =
        (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) := by
    exact congrArg
      (fun X : GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        (X : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
      rows.2
  let i : Module.Dual F2 (SmallLabelSpace 2 r) →ₗ[F2]
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
    LinearMap.codRestrict
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
      L.dualMap
      (by
        intro φ
        rw [← hcarrier]
        exact LinearMap.mem_range_self L.dualMap φ)
  refine LinearEquiv.ofBijective i ⟨?_, ?_⟩
  · intro φ ψ hφψ
    apply LinearMap.dualMap_injective_of_surjective rows.1.2
    exact congrArg Subtype.val hφψ
  · intro x
    have hx : (x : Module.Dual F2 (AffineLabelSpace 2 m)) ∈ LinearMap.range L.dualMap := by
      rw [hcarrier]
      exact x.2
    rcases hx with ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    apply Subtype.ext
    exact hφ

theorem surjectiveRowsDualImageFiberToLinearEquiv_bijective {m r : ℕ}
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    Function.Bijective (surjectiveRowsDualImageFiberToLinearEquiv (m := m) (r := r) W) := by
  classical
  constructor
  · intro rows₁ rows₂ heq
    apply Subtype.ext
    apply Subtype.ext
    have hdual :
        (binaryMatrixEvalLinear rows₁.1.1).dualMap =
          (binaryMatrixEvalLinear rows₂.1.1).dualMap := by
      ext φ x
      have hlin := LinearMap.congr_fun
        (congrArg LinearEquiv.toLinearMap heq) φ
      exact LinearMap.congr_fun (congrArg Subtype.val hlin)
        (Pi.single x (1 : F2) : AffineLabelSpace 2 m)
    have hdd := congrArg LinearMap.dualMap hdual
    have hL :
        binaryMatrixEvalLinear rows₁.1.1 =
          binaryMatrixEvalLinear rows₂.1.1 :=
      (Module.dualMap_dualMap_eq_iff F2 (AffineLabelSpace 2 m)).mp hdd
    have hrows := congrArg linearMapToBinaryMatrixRows hL
    simpa using hrows
  · intro e
    let i : Module.Dual F2 (SmallLabelSpace 2 r) →ₗ[F2]
        Module.Dual F2 (AffineLabelSpace 2 m) :=
      (Submodule.subtype (W : Submodule F2
        (Module.Dual F2 (AffineLabelSpace 2 m)))).comp e.toLinearMap
    have hi : Function.Injective i := by
      intro φ ψ hφψ
      apply e.injective
      apply Subtype.ext
      exact hφψ
    let L : AffineLabelSpace 2 m →ₗ[F2] SmallLabelSpace 2 r :=
      linearMapOfDualMap i
    have hL_surj : Function.Surjective L :=
      linearMapOfDualMap_surjective_of_injective hi
    have hdual : L.dualMap = i := by
      simp [L, i]
    have hrange :
        LinearMap.range L.dualMap =
          (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) := by
      rw [hdual]
      change LinearMap.range
          ((Submodule.subtype
            (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))).comp e.toLinearMap) =
        (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    let rows : SurjectiveBinaryMatrixRows m r :=
      surjectiveBinaryMatrixRowsOfLinearMap L hL_surj
    have hrows_dual : surjectiveBinaryMatrixRowsDualImageF2 rows = W := by
      apply GrassmannAgreement.GrassmannSubspace.ext
      change LinearMap.range (binaryMatrixEvalLinear (linearMapToBinaryMatrixRows L)).dualMap =
        (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
      rw [binaryMatrixEvalLinear_linearMapToBinaryMatrixRows, hrange]
    refine ⟨⟨rows, hrows_dual⟩, ?_⟩
    apply LinearEquiv.ext
    intro φ
    apply Subtype.ext
    change (binaryMatrixEvalLinear rows.1).dualMap φ = e φ
    have hrows_eval : binaryMatrixEvalLinear rows.1 = L := by
      change binaryMatrixEvalLinear (linearMapToBinaryMatrixRows L) = L
      simp
    rw [hrows_eval, hdual]
    rfl

/-- The dual-image fiber as a type is equivalent to the type of bases of that image. -/
def surjectiveRowsDualImageFiberEquivLinearEquiv {m r : ℕ}
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    SurjectiveBinaryMatrixRowsDualImageFiber m r W ≃
      (Module.Dual F2 (SmallLabelSpace 2 r) ≃ₗ[F2]
        (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) :=
  Equiv.ofBijective (surjectiveRowsDualImageFiberToLinearEquiv (m := m) (r := r) W)
    (surjectiveRowsDualImageFiberToLinearEquiv_bijective (m := m) (r := r) W)

/-- Change the codomain of a linear-equivalence type by a fixed codomain equivalence. -/
def linearEquivCodomainEquiv {K V W W' : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W']
    (e : W ≃ₗ[K] W') :
    (V ≃ₗ[K] W) ≃ (V ≃ₗ[K] W') where
  toFun f := f.trans e
  invFun f := f.trans e.symm
  left_inv f := by
    ext x
    simp
  right_inv f := by
    ext x
    simp

/-- The surjective-row fibers over two right dual images are equivalent. -/
def surjectiveBinaryMatrixRowsDualImageFiberEquiv
    {m r : ℕ}
    (W W₀ :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    SurjectiveBinaryMatrixRowsDualImageFiber m r W ≃
      SurjectiveBinaryMatrixRowsDualImageFiber m r W₀ := by
  classical
  letI : Module.Free F2
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace F2
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
  letI : Module.Free F2
      (W₀ : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace F2
      (W₀ : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
  let eWW₀ :
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ≃ₗ[F2]
        (W₀ : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
    LinearEquiv.ofFinrankEq
      (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
      (W₀ : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
      (by rw [W.finrank_eq, W₀.finrank_eq])
  exact (surjectiveRowsDualImageFiberEquivLinearEquiv (m := m) (r := r) W).trans
    ((linearEquivCodomainEquiv
      (K := F2)
      (V := Module.Dual F2 (SmallLabelSpace 2 r))
      (W := (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
      (W' := (W₀ : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
      eWW₀).trans
      (surjectiveRowsDualImageFiberEquivLinearEquiv (m := m) (r := r) W₀).symm)

/-- The surjective-row fibers over two right dual images have the same cardinality. -/
theorem surjectiveBinaryMatrixRowsDualImageFiber_card_eq
    {m r : ℕ}
    (W W₀ :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    Fintype.card (SurjectiveBinaryMatrixRowsDualImageFiber m r W) =
      Fintype.card (SurjectiveBinaryMatrixRowsDualImageFiber m r W₀) := by
  exact Fintype.card_congr
    (surjectiveBinaryMatrixRowsDualImageFiberEquiv (m := m) (r := r) W W₀)

/-- Surjective row matrices grouped by their dual image. -/
def surjectiveBinaryMatrixRowsEquivDualImageSigma (m r : ℕ) :
    SurjectiveBinaryMatrixRows m r ≃
      Sigma (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        SurjectiveBinaryMatrixRowsDualImageFiber m r W) where
  toFun rows := ⟨surjectiveBinaryMatrixRowsDualImageF2 rows, ⟨rows, rfl⟩⟩
  invFun x := x.2.1
  left_inv rows := rfl
  right_inv x := by
    rcases x with ⟨W, rows, hrows⟩
    dsimp
    cases hrows
    rfl

/--
Uniform surjective binary row matrices have uniform dual-image marginal on the right Grassmannian.
-/
theorem surjectiveBinaryMatrixRows_dualImageF2_uniform
    {m r : ℕ}
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (pred :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r → Prop)
    [DecidablePred pred] :
    Probability.avg (fun rows : SurjectiveBinaryMatrixRows m r =>
        if pred (surjectiveBinaryMatrixRowsDualImageF2 rows) then (1 : ℝ) else 0) =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        if pred W then (1 : ℝ) else 0) := by
  classical
  have :
      ∀ W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r,
        Nonempty (SurjectiveBinaryMatrixRowsDualImageFiber m r W) := by
    intro W
    rcases exists_surjectiveBinaryMatrixRows_dualImageF2_eq (m := m) (r := r) W with
      ⟨rows, hrows⟩
    exact ⟨⟨rows, hrows⟩⟩
  rcases (inferInstance :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r)) with
    ⟨W₀⟩
  let n : ℕ := Fintype.card (SurjectiveBinaryMatrixRowsDualImageFiber m r W₀)
  have hcard :
      ∀ W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r,
        Fintype.card (SurjectiveBinaryMatrixRowsDualImageFiber m r W) = n := by
    intro W
    exact surjectiveBinaryMatrixRowsDualImageFiber_card_eq (m := m) (r := r) W W₀
  calc
    Probability.avg (fun rows : SurjectiveBinaryMatrixRows m r =>
        if pred (surjectiveBinaryMatrixRowsDualImageF2 rows) then (1 : ℝ) else 0)
        =
      Probability.avg
        (fun x : Sigma (fun W :
          GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
          SurjectiveBinaryMatrixRowsDualImageFiber m r W) =>
          if pred x.1 then (1 : ℝ) else 0) := by
        rw [← GrassmannAgreement.avg_comp_equiv
          (surjectiveBinaryMatrixRowsEquivDualImageSigma m r)
          (fun x : Sigma (fun W :
            GrassmannAgreement.GrassmannSubspace F2
              (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
            SurjectiveBinaryMatrixRowsDualImageFiber m r W) =>
            if pred x.1 then (1 : ℝ) else 0)]
        rfl
    _ =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        if pred W then (1 : ℝ) else 0) := by
        exact GrassmannAgreement.avg_sigma_fst_of_fiber_card_const
          n hcard
          (fun W :
            GrassmannAgreement.GrassmannSubspace F2
              (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
            if pred W then (1 : ℝ) else 0)

/-- Passing from a quotient patch to its surjective rows preserves the dual image. -/
theorem quotientPatch_dualImageF2_eq_surjectiveRowsDualImageF2
    {m r : ℕ} (patch : QuotientPatch 2 m r) :
    patch.dualImageF2 =
      surjectiveBinaryMatrixRowsDualImageF2
        ((quotientPatchEquivSurjectiveRowsProd m r patch).1) := by
  apply GrassmannAgreement.GrassmannSubspace.ext
  rfl

/--
The affine shift in a quotient patch is independent of, and invisible to, the dual image.
Consequently any dual-image event under uniform quotient patches is the corresponding event under
uniform surjective binary row matrices.
-/
theorem quotientPatch_dualImageF2_avg_eq_surjectiveRows_avg
    {m r : ℕ}
    (pred :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r → Prop)
    [DecidablePred pred] :
    Probability.avg (fun patch : QuotientPatch 2 m r =>
        if pred patch.dualImageF2 then (1 : ℝ) else 0) =
      Probability.avg (fun rows : SurjectiveBinaryMatrixRows m r =>
        if pred (surjectiveBinaryMatrixRowsDualImageF2 rows) then (1 : ℝ) else 0) := by
  classical
  let e := quotientPatchEquivSurjectiveRowsProd m r
  have hequiv :
      Probability.avg (fun patch : QuotientPatch 2 m r =>
          if pred patch.dualImageF2 then (1 : ℝ) else 0) =
        Probability.avg (fun p : SurjectiveBinaryMatrixRows m r × SmallLabelSpace 2 r =>
          if pred (surjectiveBinaryMatrixRowsDualImageF2 p.1) then (1 : ℝ) else 0) := by
    refine avg_equiv e
      (fun patch : QuotientPatch 2 m r =>
        if pred patch.dualImageF2 then (1 : ℝ) else 0)
      (fun p : SurjectiveBinaryMatrixRows m r × SmallLabelSpace 2 r =>
        if pred (surjectiveBinaryMatrixRowsDualImageF2 p.1) then (1 : ℝ) else 0)
      ?_
    intro patch
    change (if pred patch.dualImageF2 then (1 : ℝ) else 0) =
      if pred
          (surjectiveBinaryMatrixRowsDualImageF2
            ((quotientPatchEquivSurjectiveRowsProd m r patch).1)) then
        (1 : ℝ)
      else 0
    rw [quotientPatch_dualImageF2_eq_surjectiveRowsDualImageF2 (m := m) (r := r) patch]
  rw [hequiv]
  exact mixedGrassmann_avg_prod_ignore_right
    (fun rows : SurjectiveBinaryMatrixRows m r =>
      if pred (surjectiveBinaryMatrixRowsDualImageF2 rows) then (1 : ℝ) else 0)

/--
Uniform quotient patches have uniform dual-image marginal on the right Grassmannian.
-/
theorem quotientPatch_dualImageF2_uniform
    {m r : ℕ}
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (pred :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r → Prop)
    [DecidablePred pred] :
    Probability.avg (fun patch : QuotientPatch 2 m r =>
        if pred patch.dualImageF2 then (1 : ℝ) else 0) =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        if pred W then (1 : ℝ) else 0) := by
  rw [quotientPatch_dualImageF2_avg_eq_surjectiveRows_avg]
  exact surjectiveBinaryMatrixRows_dualImageF2_uniform (m := m) (r := r) pred

/-- Quotient patches with a prescribed dual image. -/
abbrev QuotientPatchDualImageFiber (m r : ℕ)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :=
  {patch : QuotientPatch 2 m r // patch.dualImageF2 = W}

/--
A quotient-patch dual-image fiber is the corresponding surjective-row dual-image fiber times the
independent affine shift.
-/
def quotientPatchDualImageFiberEquivRowsProd (m r : ℕ)
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    QuotientPatchDualImageFiber m r W ≃
      SurjectiveBinaryMatrixRowsDualImageFiber m r W × SmallLabelSpace 2 r where
  toFun patch :=
    let p := quotientPatchEquivSurjectiveRowsProd m r patch.1
    (⟨p.1, (quotientPatch_dualImageF2_eq_surjectiveRowsDualImageF2
      (m := m) (r := r) patch.1).symm.trans patch.2⟩, p.2)
  invFun p :=
    ⟨(quotientPatchEquivSurjectiveRowsProd m r).symm (p.1.1, p.2), by
      have hdual := quotientPatch_dualImageF2_eq_surjectiveRowsDualImageF2
        (m := m) (r := r)
        ((quotientPatchEquivSurjectiveRowsProd m r).symm (p.1.1, p.2))
      rw [hdual]
      change surjectiveBinaryMatrixRowsDualImageF2
          ((quotientPatchEquivSurjectiveRowsProd m r
            ((quotientPatchEquivSurjectiveRowsProd m r).symm (p.1.1, p.2))).1) = W
      simp [p.1.2]⟩
  left_inv patch := by
    apply Subtype.ext
    simp
  right_inv p := by
    cases p with
    | mk rows shift =>
        apply Prod.ext
        · apply Subtype.ext
          simp
        · simp

/-- Quotient-patch fibers over two right dual images are equivalent. -/
def quotientPatchDualImageFiberEquiv
    {m r : ℕ}
    (W W₀ :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    QuotientPatchDualImageFiber m r W ≃ QuotientPatchDualImageFiber m r W₀ :=
  (quotientPatchDualImageFiberEquivRowsProd m r W).trans <|
    (Equiv.prodCongr
      (surjectiveBinaryMatrixRowsDualImageFiberEquiv (m := m) (r := r) W W₀)
      (Equiv.refl (SmallLabelSpace 2 r))).trans
      (quotientPatchDualImageFiberEquivRowsProd m r W₀).symm

/-- Quotient-patch fibers over two right dual images have the same cardinality. -/
theorem quotientPatchDualImageFiber_card_eq
    {m r : ℕ}
    (W W₀ :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    Fintype.card (QuotientPatchDualImageFiber m r W) =
      Fintype.card (QuotientPatchDualImageFiber m r W₀) := by
  exact Fintype.card_congr (quotientPatchDualImageFiberEquiv (m := m) (r := r) W W₀)

/-- Quotient patches are exactly the sigma type of their dual image and a patch in that fiber. -/
def quotientPatchEquivDualImageSigma (m r : ℕ) :
    QuotientPatch 2 m r ≃
      Sigma (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        QuotientPatchDualImageFiber m r W) where
  toFun patch := ⟨patch.dualImageF2, ⟨patch, rfl⟩⟩
  invFun x := x.2.1
  left_inv patch := rfl
  right_inv x := by
    rcases x with ⟨W, patch, hpatch⟩
    dsimp
    cases hpatch
    rfl

/-- Reindexing a quotient-patch sum by first grouping patches according to dual image. -/
theorem quotientPatch_sum_eq_sum_dualImageFiber
    {m r : ℕ}
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (F : QuotientPatch 2 m r → ℝ) :
    (∑ patch : QuotientPatch 2 m r, F patch) =
      ∑ W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r,
        ∑ patch : QuotientPatchDualImageFiber m r W, F patch.1 := by
  classical
  have hsum :=
    Fintype.sum_equiv (quotientPatchEquivDualImageSigma m r)
      F
      (fun x :
        Sigma (fun W :
          GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
          QuotientPatchDualImageFiber m r W) => F x.2.1)
      (fun _ => rfl)
  simpa [Fintype.sum_sigma] using hsum

/--
Exact finite disintegration of the uniform quotient-patch average by dual image.

This is deliberately stated without a uniformity claim for the dual-image marginal.  The separate
remaining counting theorem is that the fiber cardinalities in this decomposition are constant.
-/
theorem quotientPatch_uniform_disintegrates_by_dualImage
    {m r : ℕ}
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (F : QuotientPatch 2 m r → ℝ) :
    Probability.avg F =
      (∑ W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r,
        ∑ patch : QuotientPatchDualImageFiber m r W, F patch.1) /
        (Fintype.card (QuotientPatch 2 m r) : ℝ) := by
  classical
  unfold Probability.avg
  rw [quotientPatch_sum_eq_sum_dualImageFiber (m := m) (r := r) F]

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
