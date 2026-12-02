import UniqueGames.EldanMoshkovitz.Sphere.Law

/-!
# The coordinate equator law for the one-slab limit

The one-slab part of Proposition 6.2.2 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To
Boolean Unique Games*, conditions the uniform sphere law on the equator orthogonal to a
distinguished axis.  This file defines the coordinate model of that conditional law.

For `N : ℕ` and an axis `l : Fin (N + 1)`, `equatorialEmbedding N l` inserts a zero in
position `l`, and `equatorialLaw N l` is the pushforward of `sphereLaw N` under it.  The file
proves that the embedding preserves the Euclidean quadratic form, the change-of-variables
formulas, and that the law is concentrated on the equator `θ l = 0` and, when `0 < N`, on the
unit sphere.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-- Insert a zero coordinate in position `l`. -/
def equatorialEmbedding (N : ℕ) (l : Fin (N + 1)) (y : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.insertNth l 0 y

/-- The coordinate insertion `equatorialEmbedding N l` is measurable (it is continuous). -/
lemma measurable_equatorialEmbedding (N : ℕ) (l : Fin (N + 1)) :
    Measurable (equatorialEmbedding N l) := by
  have hcont : Continuous (equatorialEmbedding N l) :=
    continuous_const.finInsertNth l continuous_id
  exact hcont.measurable

@[simp] lemma equatorialEmbedding_apply_same (N : ℕ) (l : Fin (N + 1))
    (y : Fin N → ℝ) :
    equatorialEmbedding N l y l = 0 := by
  simp [equatorialEmbedding]

@[simp] lemma equatorialEmbedding_apply_succAbove (N : ℕ) (l : Fin (N + 1))
    (y : Fin N → ℝ) (j : Fin N) :
    equatorialEmbedding N l y (l.succAbove j) = y j := by
  simp [equatorialEmbedding]

/-- Inserting a zero coordinate preserves the Euclidean quadratic form. -/
lemma dotProduct_equatorialEmbedding (N : ℕ) (l : Fin (N + 1)) (y : Fin N → ℝ) :
    equatorialEmbedding N l y ⬝ᵥ equatorialEmbedding N l y = y ⬝ᵥ y := by
  rw [show equatorialEmbedding N l y ⬝ᵥ equatorialEmbedding N l y =
      ∑ i : Fin (N + 1), equatorialEmbedding N l y i * equatorialEmbedding N l y i from rfl]
  rw [Fin.sum_univ_succAbove (fun i : Fin (N + 1) =>
    equatorialEmbedding N l y i * equatorialEmbedding N l y i) l]
  simp [equatorialEmbedding]
  rfl

/-- The law in `ℝᴺ⁺¹` of a uniform unit vector in the equator orthogonal to the axis `l`. -/
def equatorialLaw (N : ℕ) (l : Fin (N + 1)) : Measure (Fin (N + 1) → ℝ) :=
  (sphereLaw N).map (equatorialEmbedding N l)

instance isProbabilityMeasure_equatorialLaw (N : ℕ) (l : Fin (N + 1)) :
    IsProbabilityMeasure (equatorialLaw N l) := by
  rw [equatorialLaw]
  infer_instance

/-- Integrals against the equatorial law are integrals over the sphere in `ℝᴺ`. -/
theorem integral_equatorialLaw {N : ℕ} (l : Fin (N + 1))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : (Fin (N + 1) → ℝ) → G)
    (hg : AEStronglyMeasurable g (equatorialLaw N l)) :
    ∫ θ, g θ ∂(equatorialLaw N l) =
      ∫ y, g (equatorialEmbedding N l y) ∂(sphereLaw N) := by
  rw [equatorialLaw]
  exact integral_map (measurable_equatorialEmbedding N l).aemeasurable hg

/-- The change-of-variables formula for `equatorialLaw` for nonnegative extended-real integrands.
-/
theorem lintegral_equatorialLaw {N : ℕ} (l : Fin (N + 1))
    (g : (Fin (N + 1) → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ θ, g θ ∂(equatorialLaw N l) =
      ∫⁻ y, g (equatorialEmbedding N l y) ∂(sphereLaw N) := by
  rw [equatorialLaw]
  exact lintegral_map hg (measurable_equatorialEmbedding N l)

/-- The equatorial law is concentrated on the hyperplane `θ l = 0`. -/
theorem ae_equatorialLaw_coordinate_eq_zero (N : ℕ) (l : Fin (N + 1)) :
    ∀ᵐ θ ∂(equatorialLaw N l), θ l = 0 := by
  rw [equatorialLaw, ae_map_iff (measurable_equatorialEmbedding N l).aemeasurable]
  · filter_upwards [] with y
    exact equatorialEmbedding_apply_same N l y
  · exact measurableSet_eq_fun (measurable_pi_apply l) measurable_const

/-- For a positive tail dimension, the equatorial law is concentrated on the unit sphere. -/
theorem ae_equatorialLaw_dotProduct_self (N : ℕ) (hN : 0 < N) (l : Fin (N + 1)) :
    ∀ᵐ θ ∂(equatorialLaw N l), θ ⬝ᵥ θ = 1 := by
  rw [equatorialLaw, ae_map_iff (measurable_equatorialEmbedding N l).aemeasurable]
  · filter_upwards [ae_dotProduct_self_sphereLaw hN] with y hy
    rw [dotProduct_equatorialEmbedding]
    exact hy
  · exact measurableSet_eq_fun measurable_dotProduct_self measurable_const

end

end UniqueGames.EldanMoshkovitz
