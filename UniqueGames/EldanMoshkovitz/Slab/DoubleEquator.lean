import UniqueGames.EldanMoshkovitz.Slab.Equator

/-!
# The coordinate codimension-two equator

The two-slab part of Proposition 6.2.2 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To
Boolean Unique Games*, ends on the unit sphere in the orthogonal complement of two directions.
This file defines the coordinate model of that sphere: `equatorialEmbedding2` inserts two zero
coordinates in the last two positions, and `equatorialLaw2` is the pushforward of the uniform
sphere law under it.  It proves the change-of-variables formula for `equatorialLaw2` and that
the law is concentrated on the two zero coordinates and, for `0 < N`, on the unit sphere.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-- Insert two zero coordinates, in the last two positions. -/
def equatorialEmbedding2 (N : ℕ) (y : Fin N → ℝ) : Fin (N + 2) → ℝ :=
  equatorialEmbedding (N + 1) (Fin.last (N + 1))
    (equatorialEmbedding N (Fin.last N) y)

/-- The uniform law on the coordinate codimension-two equator. -/
def equatorialLaw2 (N : ℕ) : Measure (Fin (N + 2) → ℝ) :=
  (sphereLaw N).map (equatorialEmbedding2 N)

lemma measurable_equatorialEmbedding2 (N : ℕ) :
    Measurable (equatorialEmbedding2 N) := by
  exact (measurable_equatorialEmbedding (N + 1) (Fin.last (N + 1))).comp
    (measurable_equatorialEmbedding N (Fin.last N))

instance isProbabilityMeasure_equatorialLaw2 (N : ℕ) :
    IsProbabilityMeasure (equatorialLaw2 N) := by
  rw [equatorialLaw2]
  infer_instance

/-- Integrals against the codimension-two equator law are integrals over the sphere in `ℝᴺ`. -/
theorem integral_equatorialLaw2 {N : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : (Fin (N + 2) → ℝ) → G)
    (hg : AEStronglyMeasurable g (equatorialLaw2 N)) :
    ∫ θ, g θ ∂(equatorialLaw2 N) =
      ∫ y, g (equatorialEmbedding2 N y) ∂(sphereLaw N) := by
  rw [equatorialLaw2]
  exact integral_map (measurable_equatorialEmbedding2 N).aemeasurable hg

@[simp] lemma equatorialEmbedding2_apply_last (N : ℕ) (y : Fin N → ℝ) :
    equatorialEmbedding2 N y (Fin.last (N + 1)) = 0 := by
  simp [equatorialEmbedding2]

@[simp] lemma equatorialEmbedding2_apply_secondLast (N : ℕ) (y : Fin N → ℝ) :
    equatorialEmbedding2 N y (Fin.castSucc (Fin.last N)) = 0 := by
  unfold equatorialEmbedding2
  rw [show Fin.castSucc (Fin.last N) =
      (Fin.last (N + 1)).succAbove (Fin.last N) by
    rw [Fin.succAbove_last_apply]]
  rw [equatorialEmbedding_apply_succAbove]
  exact equatorialEmbedding_apply_same N (Fin.last N) y

lemma dotProduct_equatorialEmbedding2 (N : ℕ) (y : Fin N → ℝ) :
    equatorialEmbedding2 N y ⬝ᵥ equatorialEmbedding2 N y = y ⬝ᵥ y := by
  unfold equatorialEmbedding2
  rw [dotProduct_equatorialEmbedding, dotProduct_equatorialEmbedding]

/-- The codimension-two law is supported on both inserted zero coordinates. -/
theorem ae_equatorialLaw2_coordinate_eq_zero (N : ℕ) :
    ∀ᵐ θ ∂(equatorialLaw2 N),
      θ (Fin.last (N + 1)) = 0 ∧ θ (Fin.castSucc (Fin.last N)) = 0 := by
  rw [equatorialLaw2, ae_map_iff (measurable_equatorialEmbedding2 N).aemeasurable]
  · filter_upwards [] with y
    exact ⟨equatorialEmbedding2_apply_last N y, equatorialEmbedding2_apply_secondLast N y⟩
  · have hset :
        {θ : Fin (N + 2) → ℝ |
          θ (Fin.last (N + 1)) = 0 ∧ θ (Fin.castSucc (Fin.last N)) = 0} =
          {θ : Fin (N + 2) → ℝ | θ (Fin.last (N + 1)) = 0} ∩
            {θ : Fin (N + 2) → ℝ | θ (Fin.castSucc (Fin.last N)) = 0} := by
      ext θ
      rfl
    rw [hset]
    exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)

/-- For a positive tail dimension, the codimension-two law is on the unit sphere. -/
theorem ae_equatorialLaw2_dotProduct_self (N : ℕ) (hN : 0 < N) :
    ∀ᵐ θ ∂(equatorialLaw2 N), θ ⬝ᵥ θ = 1 := by
  rw [equatorialLaw2, ae_map_iff (measurable_equatorialEmbedding2 N).aemeasurable]
  · filter_upwards [ae_dotProduct_self_sphereLaw hN] with y hy
    rw [dotProduct_equatorialEmbedding2]
    exact hy
  · exact measurableSet_eq_fun measurable_dotProduct_self measurable_const

end
end UniqueGames.EldanMoshkovitz
