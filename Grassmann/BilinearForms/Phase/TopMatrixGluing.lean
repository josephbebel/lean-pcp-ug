import Mathlib.LinearAlgebra.Matrix.ToLin
import Grassmann.BilinearForms.Phase.RestrictionStability

/-!
# Matrix-coordinate top-derivative gluing

Pure-power gluing (Phase H of the robust generalized-cross theorem, see
`Grassmann.BilinearForms.MainTheorem`) assumes a classification of top tensors restricted to
every small subspace. This file shows that it suffices to classify restrictions along every
matrix `V : MatrixSpace q d` with `d` small, which is the form produced by the restriction
argument of the induction on row width, and combines this with the classification of
restricted top tensors to glue the top tensors of a rounded phase system to one global pure
power (`phaseCocycleTopTensorGluing_of_uniformClose`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Every linear parameterization of binary row vectors is represented by a restriction
matrix, and `rowMulTransposeLinearMap` recovers the original linear map. -/
theorem rowMulTransposeLinearMap_toMatrix'
    {q d : ℕ} (L : (Fin d → F2) →ₗ[F2] (Fin q → F2)) :
    rowMulTransposeLinearMap (LinearMap.toMatrix' L) = L := by
  apply LinearMap.ext
  intro z
  funext j
  change (∑ i, z i * (LinearMap.toMatrix' L) j i) = L z j
  calc
    (∑ i, z i * (LinearMap.toMatrix' L) j i) =
        ∑ i, (LinearMap.toMatrix' L) j i * z i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    _ = L z j := congrFun (LinearMap.toMatrix'_mulVec L z) j

/-- Pure-power gluing in matrix coordinates. If, for every `d ≤ max m 2` and every
`V : MatrixSpace q d`, all the tensors `T j` restricted along `V` are zero or the pure power of
one common local root, then either all `T j` vanish or they are multiples `c j` of the pure
power of one nonzero global functional, with some `c j ≠ 0`. -/
theorem purePowerGluing_of_matrixRestrictions
    {q m : ℕ} {J : Type*} (hm : 0 < m)
    (T : J → ((Fin m → Fin q → F2) →ₘₗ[F2] F2))
    (hlocal : ∀ d : ℕ, d ≤ max m 2 → ∀ V : MatrixSpace q d,
      ∃ localRoot : (Fin d → F2) →ₗ[F2] F2, ∀ j,
        (T j).compLinearMap (fun _ ↦ rowMulTransposeLinearMap V) = 0 ∨
          (T j).compLinearMap (fun _ ↦ rowMulTransposeLinearMap V) =
            linearPurePower m localRoot) :
    (∀ j, T j = 0) ∨
      ∃ v : (Fin q → F2) →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : J → F2,
        (∀ j, T j = c j • linearPurePower m v) ∧ ∃ j, c j ≠ 0 := by
  apply purePowerGluing hm T
  intro W hW
  let d := Module.finrank F2 W
  let e : (Fin d → F2) ≃ₗ[F2] W :=
    LinearEquiv.ofFinrankEq (Fin d → F2) W (by simp [d])
  let L : (Fin d → F2) →ₗ[F2] (Fin q → F2) := W.subtype.comp e.toLinearMap
  let V : MatrixSpace q d := LinearMap.toMatrix' L
  obtain ⟨localRoot, hclass⟩ := hlocal d (by simpa [d] using hW) V
  refine ⟨localRoot.comp e.symm.toLinearMap, ?_⟩
  intro j
  have hmatrix := hclass j
  rw [rowMulTransposeLinearMap_toMatrix' L] at hmatrix
  rcases hmatrix with hzero | hpure
  · left
    apply (MultilinearMap.comp_linearEquiv_eq_zero_iff
      (restrictMultilinear (T j) W) (fun _ ↦ e)).mp
    change (T j).compLinearMap (fun _ ↦ L) = 0
    exact hzero
  · right
    apply MultilinearMap.compLinearMap_injective
      (fun _ ↦ e.toLinearMap) (fun _ ↦ e.surjective)
    change (T j).compLinearMap (fun _ ↦ L) =
      (linearPurePower m (localRoot.comp e.symm.toLinearMap)).compLinearMap
        (fun _ ↦ e.toLinearMap)
    rw [linearPurePower_compLinearMap]
    convert hpure using 1
    ext z
    simp

/-- The number of binary directions is monotone in the ambient dimension. -/
theorem card_binaryDirections_mono {d D : ℕ} (h : d ≤ D) :
    Fintype.card (Fin d → F2) ≤ Fintype.card (Fin D → F2) := by
  apply Fintype.card_le_of_injective (f := fun x i ↦
    if hi : i.1 < d then x ⟨i.1, hi⟩ else 0)
  intro x y hxy
  funext i
  have hi := congrFun hxy ⟨i.1, lt_of_lt_of_le i.2 h⟩
  simp at hi
  exact hi

/-- An active global pure power determines the local root on every restriction where its
pullback is nonzero. This is the uniqueness step used in the Phase I hyperplane transfer. -/
theorem localRoot_eq_comp_of_active_purePowerRestriction
    {q d m : ℕ} (hm : 0 < m)
    (T : ((Fin m → Fin q → F2) →ₘₗ[F2] F2))
    (v : (Fin q → F2) →ₗ[F2] F2) (c : F2) (hc : c ≠ 0)
    (L : (Fin d → F2) →ₗ[F2] (Fin q → F2))
    (localRoot : (Fin d → F2) →ₗ[F2] F2)
    (hglobal : T = c • linearPurePower m v)
    (hlocal : T.compLinearMap (fun _ ↦ L) = 0 ∨
      T.compLinearMap (fun _ ↦ L) = linearPurePower m localRoot)
    (hpullback : v.comp L ≠ 0) :
    localRoot = v.comp L := by
  have hcOne : c = 1 := (f2_eq_zero_or_one c).resolve_left (fun hzero ↦ hc hzero)
  have hrestriction : T.compLinearMap (fun _ ↦ L) =
      linearPurePower m (v.comp L) := by
    rw [hglobal, hcOne, one_smul, linearPurePower_compLinearMap]
  rcases hlocal with hzero | hpure
  · exfalso
    exact (linearPurePower_ne_zero hm (v.comp L)).2 hpullback
      (hrestriction.symm.trans hzero)
  · apply linearPurePower_injective hm
    exact hpure.symm.trans hrestriction

/-- Global gluing of top tensors (Phase H). Assume the robust theorem at every row width
`d ≤ max (k + 1) 2`, and a phase system `Psi` (degree at most `k`, cocyclic, exactly flat)
within `rho` of the derivative system of `g`, with the smallness and separation inequalities.
Then either every phase of `Psi` has degree at most `k - 1`, or there is a nonzero functional
`v` such that every top tensor `phaseCocycleTopTensor` of `Psi` is `c r • linearPurePower (k + 1)
v`, and for each `r` with `c r ≠ 0` the phase `Psi r t` drops degree exactly when `v t = 0`. -/
theorem phaseCocycleTopTensorGluing_of_uniformClose
    {p q k : ℕ} {delta eta rho : ℝ} (hk : 0 < k)
    (g : MatrixSpace p q → Sign) (Psi : PhaseSystem p q)
    (hdegree : ∀ r s, PhaseDegreeAtMost k (Psi r s))
    (hcocycle : ∀ r s t z, Psi r (s + t) z = Psi r s (z + t) * Psi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ s T,
      phaseSystemFlatProduct Psi a s T = 1)
    (hrobust : ∀ d : ℕ, d ≤ max (k + 1) 2 →
      ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
        highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
          ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (hclose : ∀ r t,
      phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Psi r t) ≤ rho)
    (hrho : 0 ≤ rho)
    (hsmall : highRankTail (fun T ↦ (g T : ℝ)) +
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin (max (k + 1) 2) → F2) : ℝ) * rho < eta)
    (hseparate :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (k - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2) :
    (∀ r t, PhaseDegreeAtMost (k - 1) (Psi r t)) ∨
      ∃ v : (Fin q → F2) →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : NonzeroVector p → F2,
        (∀ r, phaseCocycleTopTensor hk (Psi r) (hcocycle r) (hdegree r) =
          c r • linearPurePower (k + 1) v) ∧
        (∀ r, c r ≠ 0 → ∀ t,
          PhaseDegreeAtMost (k - 1) (Psi r t) ↔ v t = 0) ∧
        ∃ r, c r ≠ 0 := by
  apply phaseCocycleHighestLayerKernel_of_purePowerGluing hk Psi hcocycle hdegree
  apply purePowerGluing_of_matrixRestrictions (m := k + 1) (Nat.succ_pos k)
  intro d hd V
  have hselected := selectedDirectionPhaseSystemTotalError_le_of_uniform
    (signDerivativePhaseSystem g) Psi V rho hclose
  have hcardNat := card_binaryDirections_mono hd
  have hcardReal :
      (Fintype.card (Fin d → F2) : ℝ) ≤
        (Fintype.card (Fin (max (k + 1) 2) → F2) : ℝ) := by
    exact_mod_cast hcardNat
  have hscaled :
      (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin d → F2) : ℝ) * rho ≤
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin (max (k + 1) 2) → F2) : ℝ) * rho := by
    gcongr
  have hglobal : highRankTail (fun T ↦ (g T : ℝ)) +
      selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Psi V < eta := by
    calc
      highRankTail (fun T ↦ (g T : ℝ)) +
          selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Psi V ≤
        highRankTail (fun T ↦ (g T : ℝ)) +
          (Fintype.card (NonzeroVector p) : ℝ) *
            (Fintype.card (Fin d → F2) : ℝ) * rho :=
        add_le_add_right hselected _
      _ ≤ highRankTail (fun T ↦ (g T : ℝ)) +
          (Fintype.card (NonzeroVector p) : ℝ) *
            (Fintype.card (Fin (max (k + 1) 2) → F2) : ℝ) * rho :=
        add_le_add_right hscaled _
      _ < eta := hsmall
  obtain ⟨v, hv⟩ := exists_restrictedPhaseCocycleTopTensorClassification
    hk g Psi V hdegree hcocycle hflat (hrobust d hd) hglobal hseparate htwo
  exact ⟨dotFunctional v, hv⟩

/-- Pure-power gluing of top derivatives in matrix coordinates (Phase H). It is enough to
classify the restriction of every top tensor along every matrix `V : MatrixSpace q d` with
`d ≤ max k 2`; the conclusion is that of `phaseTopDerivativeGluing`. -/
theorem phaseTopDerivativeGluing_of_matrixRestrictions
    {q k : ℕ} {J : Type*} (hk : 0 < k)
    (phases : J → (Fin q → F2) → Circle)
    (hdegree : ∀ j, PhaseDegreeAtMost k (phases j))
    (hlocal : ∀ d : ℕ, d ≤ max k 2 → ∀ V : MatrixSpace q d,
      ∃ localRoot : (Fin d → F2) →ₗ[F2] F2, ∀ j,
        (topDerivativeMultilinear hk (phases j) (hdegree j)).compLinearMap
              (fun _ ↦ rowMulTransposeLinearMap V) = 0 ∨
          (topDerivativeMultilinear hk (phases j) (hdegree j)).compLinearMap
                (fun _ ↦ rowMulTransposeLinearMap V) =
            linearPurePower k localRoot) :
    (∀ j, PhaseDegreeAtMost (k - 1) (phases j)) ∨
      ∃ v : (Fin q → F2) →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : J → F2,
        (∀ j, topDerivativeMultilinear hk (phases j) (hdegree j) =
          c j • linearPurePower k v) ∧
        ∀ j, PhaseDegreeAtMost (k - 1) (phases j) ↔ c j = 0 := by
  apply phaseTopDerivativeGluing hk phases hdegree
  intro W hW
  let d := Module.finrank F2 W
  let e : (Fin d → F2) ≃ₗ[F2] W :=
    LinearEquiv.ofFinrankEq (Fin d → F2) W (by simp [d])
  let L : (Fin d → F2) →ₗ[F2] (Fin q → F2) := W.subtype.comp e.toLinearMap
  let V : MatrixSpace q d := LinearMap.toMatrix' L
  obtain ⟨localRoot, hclass⟩ := hlocal d (by simpa [d] using hW) V
  refine ⟨localRoot.comp e.symm.toLinearMap, ?_⟩
  intro j
  rw [topDerivativeMultilinear_restrict hk (phases j) (hdegree j) W]
  have hmatrix := hclass j
  rw [rowMulTransposeLinearMap_toMatrix' L] at hmatrix
  rcases hmatrix with hzero | hpure
  · left
    apply (MultilinearMap.comp_linearEquiv_eq_zero_iff
      (restrictMultilinear
        (topDerivativeMultilinear hk (phases j) (hdegree j)) W)
      (fun _ ↦ e)).mp
    change (topDerivativeMultilinear hk (phases j) (hdegree j)).compLinearMap
      (fun _ ↦ L) = 0
    exact hzero
  · right
    apply MultilinearMap.compLinearMap_injective
      (fun _ ↦ e.toLinearMap) (fun _ ↦ e.surjective)
    change (topDerivativeMultilinear hk (phases j) (hdegree j)).compLinearMap
        (fun _ ↦ L) =
      (linearPurePower k (localRoot.comp e.symm.toLinearMap)).compLinearMap
        (fun _ ↦ e.toLinearMap)
    rw [linearPurePower_compLinearMap]
    convert hpure using 1
    ext z
    simp

end
end Grassmann.BilinearForms
