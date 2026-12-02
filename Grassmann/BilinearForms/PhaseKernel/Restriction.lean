import Grassmann.BilinearForms.Phase.AffineRestriction

/-!
# Two- and three-direction restrictions for the complete phase kernel

This file constructs the restrictions used in the complete phase-kernel theorem (Phase I in the
outline of `Grassmann.BilinearForms.MainTheorem`). For a functional `v` on `F₂^q`, a direction
`t ∈ ker v` and a direction `s` with `v s = 1`, the matrix with columns `t, s` parametrizes a
plane on which `ker v` pulls back to the line `{z | z 1 = 0}`; adding a third column `x` lets one
evaluate a global ruling phase at the point `x`. For functions with zero Fourier tail, the
derivative phases of the restricted row-ruling marginals recover the global ones, so triviality
on all restrictions gives triviality of the global phases in every direction of `ker v`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The matrix whose two columns are the directions `t` and `s`. -/
def twoDirectionMatrix {q : ℕ} (t s : Fin q → F2) : MatrixSpace q 2 :=
  fun j i => if i = 0 then t j else s j

/-- `rowMulTranspose (twoDirectionMatrix t s) z = z 0 • t + z 1 • s`. -/
theorem rowMulTranspose_twoDirectionMatrix {q : ℕ}
    (t s : Fin q → F2) (z : Fin 2 → F2) :
    rowMulTranspose (twoDirectionMatrix t s) z = z 0 • t + z 1 • s := by
  funext j
  simp [rowMulTranspose, twoDirectionMatrix, Fin.sum_univ_two]

/-- If `v t = 0` and `v s = 1`, then `v` pulls back along the two-direction matrix to the second
coordinate. -/
theorem binaryFunctional_rowMulTranspose_twoDirectionMatrix
    {q : ℕ} (v : (Fin q → F2) →ₗ[F2] F2)
    (t s : Fin q → F2) (ht : v t = 0) (hs : v s = 1) (z : Fin 2 → F2) :
    v (rowMulTranspose (twoDirectionMatrix t s) z) = z 1 := by
  rw [rowMulTranspose_twoDirectionMatrix, map_add, map_smul, map_smul, ht, hs]
  simp

/-- If `v t = 0` and `v s = 1`, the preimage of `ker v` in the plane parametrized by the
two-direction matrix is the line `{z | z 1 = 0}`. -/
theorem preimage_kernel_twoDirectionMatrix
    {q : ℕ} (v : (Fin q → F2) →ₗ[F2] F2)
    (t s : Fin q → F2) (ht : v t = 0) (hs : v s = 1) :
    {z : Fin 2 → F2 | rowMulTranspose (twoDirectionMatrix t s) z ∈ LinearMap.ker v} =
      {z : Fin 2 → F2 | z 1 = 0} := by
  ext z
  change v (rowMulTranspose (twoDirectionMatrix t s) z) = 0 ↔ z 1 = 0
  rw [binaryFunctional_rowMulTranspose_twoDirectionMatrix v t s ht hs]

/-- The matrix whose three columns are the kernel direction `t`, the transverse direction `s`, and
an evaluation point `x`. -/
def threeDirectionMatrix {q : ℕ}
    (t s x : Fin q → F2) : MatrixSpace q 3 :=
  fun j i => if i = 0 then t j else if i = 1 then s j else x j

/-- The first standard basis vector of `F₂³`, which `threeDirectionMatrix t s x` maps to `t`. -/
def firstCoordinate3 : Fin 3 → F2 :=
  fun i => if i = 0 then 1 else 0

/-- The third standard basis vector of `F₂³`, which `threeDirectionMatrix t s x` maps to `x`. -/
def thirdCoordinate3 : Fin 3 → F2 :=
  fun i => if i = 2 then 1 else 0

/-- Coordinates in the three-direction restriction recover the expected linear combination. -/
theorem rowMulTranspose_threeDirectionMatrix {q : ℕ}
    (t s x : Fin q → F2) (a : Fin 3 → F2) :
    rowMulTranspose (threeDirectionMatrix t s x) a =
      a 0 • t + a 1 • s + a 2 • x := by
  funext j
  simp [rowMulTranspose, threeDirectionMatrix, Fin.sum_univ_succ, add_assoc]

/-- If `v t = 0` and `v s = 1`, then `v` pulls back along the three-direction matrix to
`a ↦ a 1 + a 2 · v x`. -/
theorem binaryFunctional_rowMulTranspose_threeDirectionMatrix
    {q : ℕ} (v : (Fin q → F2) →ₗ[F2] F2)
    (t s x : Fin q → F2) (ht : v t = 0) (hs : v s = 1) (a : Fin 3 → F2) :
    v (rowMulTranspose (threeDirectionMatrix t s x) a) = a 1 + a 2 * v x := by
  rw [rowMulTranspose_threeDirectionMatrix, map_add, map_add, map_smul, map_smul,
    map_smul, ht, hs]
  simp

/-- If `v t = 0` and `v s = 1`, the preimage of `ker v` under the three-direction matrix is
`{a | a 1 + a 2 · v x = 0}`. -/
theorem preimage_kernel_threeDirectionMatrix
    {q : ℕ} (v : (Fin q → F2) →ₗ[F2] F2)
    (t s x : Fin q → F2) (ht : v t = 0) (hs : v s = 1) :
    {a : Fin 3 → F2 | rowMulTranspose (threeDirectionMatrix t s x) a ∈ LinearMap.ker v} =
      {a : Fin 3 → F2 | a 1 + a 2 * v x = 0} := by
  ext a
  change v (rowMulTranspose (threeDirectionMatrix t s x) a) = 0 ↔
    a 1 + a 2 * v x = 0
  rw [binaryFunctional_rowMulTranspose_threeDirectionMatrix v t s x ht hs]

/-- If `⟨v, s⟩ = 1`, the column readout of the transposed three-direction matrix along `v` is
nonzero. -/
theorem columnReadout_threeDirectionMatrix_transpose_ne_zero
    {q : ℕ} (v t s x : Fin q → F2) (hs : dotProduct v s = 1) :
    columnReadout (threeDirectionMatrix t s x).transpose v ≠ 0 := by
  intro hzero
  have h := congrFun hzero (1 : Fin 3)
  simp [columnReadout_apply, threeDirectionMatrix, mul_comm] at h
  change (∑ i, v i * s i) = 1 at hs
  rw [hs] at h
  exact one_ne_zero h

/-- Pointwise identification of restricted phases: for the rank-at-most-one projection of `f`,
the derivative phase of the restricted row-ruling marginal in the first coordinate, evaluated
at the third coordinate, equals the global derivative phase in direction `t` at `x`. -/
theorem derivativeUnitPhase_threeDirectionRestriction_first_third
    {p q : ℕ} (f : MatrixSpace p q → ℝ) (u : NonzeroVector p)
    (t s x : Fin q → F2) :
    derivativeUnitPhase
        (rowRulingMarginal
          (affineRestriction (rankAtMostOneProjection f) 0
            (threeDirectionMatrix t s x)) u)
        firstCoordinate3 thirdCoordinate3 =
      derivativeUnitPhase (rowRulingMarginal f u) t x := by
  have hrestriction := derivativeUnitPhase_rowRulingMarginal_affineRestriction
    f (0 : MatrixSpace p q) (threeDirectionMatrix t s x) u firstCoordinate3
  have hvalue := congrFun hrestriction thirdCoordinate3
  have hfirst : rowMulTranspose (threeDirectionMatrix t s x) firstCoordinate3 = t := by
    rw [rowMulTranspose_threeDirectionMatrix]
    simp [firstCoordinate3]
  have hthird : rowMulTranspose (threeDirectionMatrix t s x) thirdCoordinate3 = x := by
    rw [rowMulTranspose_threeDirectionMatrix]
    simp [thirdCoordinate3]
  have hbase : rowReadout u.1 (0 : MatrixSpace p q) = 0 := by
    ext j
    simp
  simp [pullbackPhase, translatePhase, rowMulTransposeHom, hfirst, hthird, hbase] at hvalue
  exact hvalue

/-- If `f` has zero Fourier tail, the identity of
`derivativeUnitPhase_threeDirectionRestriction_first_third` holds for `f` itself rather than
only for its rank-at-most-one projection. -/
theorem derivativeUnitPhase_threeDirectionRestriction_first_third_of_highRankTail_eq_zero
    {p q : ℕ} (f : MatrixSpace p q → ℝ) (hf : highRankTail f = 0)
    (u : NonzeroVector p) (t s x : Fin q → F2) :
    derivativeUnitPhase
        (rowRulingMarginal
          (affineRestriction f 0 (threeDirectionMatrix t s x)) u)
        firstCoordinate3 thirdCoordinate3 =
      derivativeUnitPhase (rowRulingMarginal f u) t x := by
  have hrestriction :
      affineRestriction f 0 (threeDirectionMatrix t s x) =
        affineRestriction (rankAtMostOneProjection f) 0 (threeDirectionMatrix t s x) := by
    funext X
    unfold affineRestriction
    rw [eq_rankAtMostOneProjection_of_highRankTail_eq_zero f hf]
  rw [hrestriction]
  exact derivativeUnitPhase_threeDirectionRestriction_first_third f u t s x

/-- Local-to-global transfer (Phase I). Let `f` have zero Fourier tail. If, for every evaluation
point `x`, every derivative phase in the first coordinate of the restricted row-ruling marginals
on the three-direction restriction `(t, s, x)` is identically one, then every global ruling
derivative phase in direction `t` is identically one. -/
theorem derivativeUnitPhase_eq_one_of_threeDirectionRestrictions
    {p q : ℕ} (f : MatrixSpace p q → ℝ) (hf : highRankTail f = 0)
    (t s : Fin q → F2)
    (hlocal : ∀ (x : Fin q → F2) (u : NonzeroVector p) (z : Fin 3 → F2),
      derivativeUnitPhase
          (rowRulingMarginal
            (affineRestriction f 0 (threeDirectionMatrix t s x)) u)
          firstCoordinate3 z = 1) :
    ∀ u : NonzeroVector p,
      derivativeUnitPhase (rowRulingMarginal f u) t = fun _ => 1 := by
  intro u
  funext x
  rw [← derivativeUnitPhase_threeDirectionRestriction_first_third_of_highRankTail_eq_zero
    f hf u t s x]
  exact hlocal x u thirdCoordinate3

/-- Hyperplane transfer (Phase I). Let `f` have zero Fourier tail and `v t = 0`. If, on every
three-direction restriction `(t, s, x)`, the restricted ruling derivative phases are identically
one in every direction mapped into `ker v`, then every global ruling derivative phase in
direction `t` is identically one. -/
theorem derivativeUnitPhase_eq_one_of_threeDirectionRestriction_kernel
    {p q : ℕ} (f : MatrixSpace p q → ℝ) (hf : highRankTail f = 0)
    (v : (Fin q → F2) →ₗ[F2] F2) (t s : Fin q → F2) (ht : v t = 0)
    (hlocal : ∀ (x : Fin q → F2) (u : NonzeroVector p)
      (a z : Fin 3 → F2),
      rowMulTranspose (threeDirectionMatrix t s x) a ∈ LinearMap.ker v →
        derivativeUnitPhase
            (rowRulingMarginal
              (affineRestriction f 0 (threeDirectionMatrix t s x)) u)
            a z = 1) :
    ∀ u : NonzeroVector p,
      derivativeUnitPhase (rowRulingMarginal f u) t = fun _ => 1 := by
  intro u
  funext x
  rw [← derivativeUnitPhase_threeDirectionRestriction_first_third_of_highRankTail_eq_zero
    f hf u t s x]
  apply hlocal x u firstCoordinate3 thirdCoordinate3
  change v (rowMulTranspose (threeDirectionMatrix t s x) firstCoordinate3) = 0
  rw [rowMulTranspose_threeDirectionMatrix]
  simp [firstCoordinate3, ht]

/-- A nonzero `F₂`-valued linear functional takes the value one somewhere. -/
theorem exists_binaryFunctional_eq_one_of_ne_zero
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (v : V →ₗ[F2] F2) (hv : v ≠ 0) :
    ∃ s, v s = 1 := by
  have hexists : ∃ s, v s ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hv
    ext s
    exact hnone s
  obtain ⟨s, hs⟩ := hexists
  refine ⟨s, ?_⟩
  rcases f2_eq_zero_or_one (v s) with hzero | hone
  · exact False.elim (hs hzero)
  · exact hone

/-- If `t ≠ 0`, `v t = 0` and `v s = 1`, the coordinate map `z ↦ z 0 • t + z 1 • s` of the
two-direction matrix is injective. -/
theorem rowMulTransposeHom_twoDirectionMatrix_injective
    {q : ℕ} (v : (Fin q → F2) →ₗ[F2] F2)
    (t s : Fin q → F2) (ht : v t = 0) (htne : t ≠ 0) (hs : v s = 1) :
    Function.Injective (rowMulTransposeHom (twoDirectionMatrix t s)) := by
  intro z w hzw
  change rowMulTranspose (twoDirectionMatrix t s) z =
    rowMulTranspose (twoDirectionMatrix t s) w at hzw
  rw [rowMulTranspose_twoDirectionMatrix, rowMulTranspose_twoDirectionMatrix] at hzw
  have hsecond : z 1 = w 1 := by
    have himage := congrArg (fun x => v x) hzw
    simp [map_add, map_smul, ht, hs] at himage
    exact himage
  rw [hsecond] at hzw
  have hfirstSmul : z 0 • t = w 0 • t := add_right_cancel hzw
  have hfirst : z 0 = w 0 := by
    rcases f2_eq_zero_or_one (z 0) with hz | hz <;>
      rcases f2_eq_zero_or_one (w 0) with hw | hw
    · exact hz.trans hw.symm
    · exfalso
      apply htne
      simpa [hz, hw] using hfirstSmul.symm
    · exfalso
      apply htne
      simpa [hz, hw] using hfirstSmul
    · exact hz.trans hw.symm
  funext i
  fin_cases i
  · exact hfirst
  · exact hsecond

/-- If `v ≠ 0`, every nonzero `t ∈ ker v` is the first column of an injectively parametrized
plane whose second column `s` satisfies `v s = 1`. -/
theorem exists_injective_twoDirectionRestriction
    {q : ℕ} (v : (Fin q → F2) →ₗ[F2] F2) (hv : v ≠ 0)
    (t : Fin q → F2) (ht : v t = 0) (htne : t ≠ 0) :
    ∃ s : Fin q → F2, v s = 1 ∧
      Function.Injective (rowMulTransposeHom (twoDirectionMatrix t s)) := by
  obtain ⟨s, hs⟩ := exists_binaryFunctional_eq_one_of_ne_zero v hv
  exact ⟨s, hs, rowMulTransposeHom_twoDirectionMatrix_injective v t s ht htne hs⟩

end
end Grassmann.BilinearForms
