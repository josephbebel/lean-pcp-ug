import Grassmann.BilinearForms.Cross.Restriction
import Grassmann.BilinearForms.FixedWidthModulus

/-!
# Affine row slices of generalized crosses

A row slice of the matrix space `F₂^{p×q}` is the affine family `T₀ + U X` for a fixed
basepoint `T₀` and `U : F₂^{p×d}`, with `X` ranging over `F₂^{d×q}`.  This file shows that
generalized crosses restrict to generalized crosses on every row slice, and (by finite Fubini) that
averaging the Hamming distance over all basepoints `T₀` recovers the global Hamming distance.
Consequently the average distance of the row slices of `g` to generalized crosses is at most the
distance of `g` itself; this is used in the localization argument for general `p`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Restrict a matrix function to the affine row slice `T₀ + U X`. -/
def rowAffineRestriction {p q d : ℕ} {α : Type*} (g : MatrixSpace p q → α)
    (T₀ : MatrixSpace p q) (U : MatrixSpace p d) : MatrixSpace d q → α :=
  fun X ↦ g (T₀ + U * X)

/-- Row readout is additive in its matrix argument. -/
theorem rowReadout_add {p q : ℕ} (u : Fin p → F2) (A B : MatrixSpace p q) :
    rowReadout u (A + B) = rowReadout u A + rowReadout u B := by
  ext j
  simp [rowReadout_apply, mul_add, Finset.sum_add_distrib]

/-- Column readout is additive in its matrix argument. -/
theorem columnReadout_add {p q : ℕ} (v : Fin q → F2) (A B : MatrixSpace p q) :
    columnReadout (A + B) v = columnReadout A v + columnReadout B v := by
  ext i
  simp [columnReadout_apply, add_mul, Finset.sum_add_distrib]

/-- Translate the input of a generalized cross by a fixed matrix. -/
def Cross.matrixTranslate {p q : ℕ} (G : Cross p q) (A : MatrixSpace p q) : Cross p q :=
  match G with
  | rowSketch u φ =>
      rowSketch u (fun z ↦ φ (rowReadout u A + z))
  | columnSketch v ψ =>
      columnSketch v (fun z ↦ ψ (columnReadout A v + z))
  | mixedCross u v hu hv σ φ ψ =>
      mixedCross u v hu hv (σ + dotProduct v (rowReadout u A))
        (fun z ↦ φ (rowReadout u A + z))
        (fun z ↦ ψ (columnReadout A v + z))

/-- Evaluation of a translated cross is translation of its evaluation. -/
@[simp] theorem Cross.matrixTranslate_apply {p q : ℕ} (G : Cross p q)
    (A T : MatrixSpace p q) :
    G.matrixTranslate A T = G (A + T) := by
  cases G with
  | rowSketch u φ =>
      simp [Cross.matrixTranslate, Cross.eval, rowReadout_add]
  | columnSketch v ψ =>
      simp [Cross.matrixTranslate, Cross.eval, columnReadout_add]
  | mixedCross u v hu hv σ φ ψ =>
      simp only [Cross.matrixTranslate, Cross.eval, rowReadout_add, columnReadout_add]
      have hbranch :
          dotProduct v (rowReadout u T) = σ + dotProduct v (rowReadout u A) ↔
            dotProduct v (rowReadout u A + rowReadout u T) = σ := by
        rw [dotProduct_add]
        constructor <;> intro h
        · calc
            dotProduct v (rowReadout u A) + dotProduct v (rowReadout u T) =
                dotProduct v (rowReadout u A) +
                  (σ + dotProduct v (rowReadout u A)) := by rw [h]
            _ = dotProduct v (rowReadout u A) +
                dotProduct v (rowReadout u A) + σ := by abel
            _ = σ := by rw [f2_add_self, zero_add]
        · calc
            dotProduct v (rowReadout u T) =
                dotProduct v (rowReadout u A) +
                  dotProduct v (rowReadout u A) + dotProduct v (rowReadout u T) := by
              rw [f2_add_self, zero_add]
            _ = dotProduct v (rowReadout u A) +
                (dotProduct v (rowReadout u A) + dotProduct v (rowReadout u T)) := by abel
            _ = dotProduct v (rowReadout u A) + σ := by rw [h]
            _ = σ + dotProduct v (rowReadout u A) := add_comm _ _
      by_cases h :
          dotProduct v (rowReadout u T) = σ + dotProduct v (rowReadout u A)
      · rw [ite_eq_left h, ite_eq_left (hbranch.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hbranch.mpr h'))]

/-- Every affine row slice of a generalized cross is again represented by a
generalized cross on the smaller row space. -/
theorem Cross.exists_eq_rowAffineRestriction {p q d : ℕ} (G : Cross p q)
    (T₀ : MatrixSpace p q) (U : MatrixSpace p d) :
    ∃ H : Cross d q, ∀ X, H X = rowAffineRestriction (fun T ↦ G T) T₀ U X := by
  let translated := G.matrixTranslate T₀
  obtain ⟨K, hK⟩ := translated.transpose.exists_eq_affineRestriction_zero U
  refine ⟨K.transpose, ?_⟩
  intro X
  rw [Cross.transpose_apply, hK X.transpose]
  unfold affineRestriction rowAffineRestriction
  simp only [zero_add, Cross.transpose_apply]
  rw [show (X.transpose * U.transpose).transpose = U * X by
    rw [Matrix.transpose_mul]
    simp]
  exact Cross.matrixTranslate_apply G T₀ (U * X)

/-- Averaging Hamming error over all affine row-slice basepoints recovers the
global Hamming error exactly. -/
theorem avg_hammingDistance_rowAffineRestriction {p q d : ℕ}
    (U : MatrixSpace p d) (g h : MatrixSpace p q → Sign) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      hammingDistance (rowAffineRestriction g T₀ U)
        (rowAffineRestriction h T₀ U)) = hammingDistance g h := by
  unfold hammingDistance rowAffineRestriction
  calc
    Probability.avg (fun T₀ : MatrixSpace p q ↦
        Probability.avg (fun X : MatrixSpace d q ↦
          if g (T₀ + U * X) = h (T₀ + U * X) then 0 else 1)) =
      Probability.avg (fun X : MatrixSpace d q ↦
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          if g (T₀ + U * X) = h (T₀ + U * X) then 0 else 1)) :=
      Probability.avg_avg_comm _
    _ = Probability.avg (fun _X : MatrixSpace d q ↦
        Probability.avg (fun T : MatrixSpace p q ↦ if g T = h T then 0 else 1)) := by
      apply Probability.avg_eq_of_const
      intro X
      exact avg_matrix_add (U * X) (fun T ↦ if g T = h T then 0 else 1)
    _ = Probability.avg (fun T : MatrixSpace p q ↦ if g T = h T then 0 else 1) :=
      Probability.avg_const _

/-- The average over basepoints `T₀` of the distance of the row slice `X ↦ g (T₀ + U X)` to the
generalized crosses is at most the distance of `g` to the generalized crosses. -/
theorem avg_generalizedCrossDistance_rowAffineRestriction_le {p q d : ℕ}
    (U : MatrixSpace p d) (g : MatrixSpace p q → Sign) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      generalizedCrossDistance (rowAffineRestriction g T₀ U)) ≤
        generalizedCrossDistance g := by
  obtain ⟨herrorsNonempty, herrorsBdd⟩ := generalizedCrossDistance_wellFounded g
  unfold generalizedCrossDistance
  rw [le_csInf_iff herrorsBdd herrorsNonempty]
  intro error herror
  rcases herror with ⟨G, rfl⟩
  calc
    Probability.avg (fun T₀ : MatrixSpace p q ↦
        sInf (Set.range fun H : Cross d q ↦
          hammingDistance (rowAffineRestriction g T₀ U) (fun X ↦ H X))) ≤
      Probability.avg (fun T₀ : MatrixSpace p q ↦
        hammingDistance (rowAffineRestriction g T₀ U)
          (rowAffineRestriction (fun T ↦ G T) T₀ U)) := by
      apply Probability.avg_le_avg
      intro T₀
      obtain ⟨H, hH⟩ := G.exists_eq_rowAffineRestriction T₀ U
      apply csInf_le
      · exact (generalizedCrossDistance_wellFounded
          (rowAffineRestriction g T₀ U)).2
      · refine ⟨H, ?_⟩
        change hammingDistance (rowAffineRestriction g T₀ U) (fun X ↦ H X) =
          hammingDistance (rowAffineRestriction g T₀ U)
            (rowAffineRestriction (fun T ↦ G T) T₀ U)
        rw [show (fun X ↦ H X) = rowAffineRestriction (fun T ↦ G T) T₀ U by
          funext X
          exact hH X]
    _ = hammingDistance g (fun T ↦ G T) :=
      avg_hammingDistance_rowAffineRestriction U g (fun T ↦ G T)

/-- If `g` has high-rank Fourier tail at most `epsilon`, the average distance of its row slices to
the generalized crosses is at most `fixedWidthGeneralizedCrossModulus p epsilon`. -/
theorem avg_generalizedCrossDistance_rowAffineRestriction_le_modulus
    (p q d : ℕ) (U : MatrixSpace p d) (g : MatrixSpace p q → Sign)
    (epsilon : ℝ) (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      generalizedCrossDistance (rowAffineRestriction g T₀ U)) ≤
        fixedWidthGeneralizedCrossModulus p epsilon := by
  exact (avg_generalizedCrossDistance_rowAffineRestriction_le U g).trans
    (generalizedCrossDistance_le_fixedWidthGeneralizedCrossModulus p q g epsilon htail)

end
end Grassmann.BilinearForms
