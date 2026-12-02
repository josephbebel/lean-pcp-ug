import UniqueGames.ConstantRegime.Triangle.Verifier.AlignedLabel

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.EdgeAcceptance

Scalar edge-soundness inequalities for the concrete triangle verifier.

This file isolates the quantitative part of the two-proof soundness statement: once the edge
acceptance is bounded by a baseline plus a weighted aligned-line sum, the latter must be large
above baseline, hence one aligned label carries large mass on both endpoints.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleEdgeScalars

def triangleEdgeBaseline (Q : ℕ) : ℝ :=
  (25 : ℝ) / 32 + 7 / (32 * Q)

theorem triangleEdgeAcceptance_le_of_line_other
    (Q : ℕ)
    (lineMass otherMass : ℝ)
    (hother : otherMass ≤ 1 - (1 : ℝ) / Q - lineMass) :
    (1 : ℝ) / Q + (7 : ℝ) / 8 * lineMass + (25 : ℝ) / 32 * otherMass
      ≤
    triangleEdgeBaseline Q + (3 : ℝ) / 32 * lineMass := by
  unfold triangleEdgeBaseline
  have hscaled :=
    mul_le_mul_of_nonneg_left hother (show 0 ≤ (25 : ℝ) / 32 by norm_num)
  calc
    (1 : ℝ) / Q + (7 : ℝ) / 8 * lineMass + (25 : ℝ) / 32 * otherMass
        ≤
      (1 : ℝ) / Q + (7 : ℝ) / 8 * lineMass
        + (25 : ℝ) / 32 * (1 - (1 : ℝ) / Q - lineMass) := by
          linarith
    _ = (25 : ℝ) / 32 + 7 / (32 * Q) + (3 : ℝ) / 32 * lineMass := by
          ring_nf

theorem lineMass_ge_of_edgeAcceptance_gt_baseline
    (Q : ℕ)
    (lineMass acc ε : ℝ)
    (hacc :
      acc ≤ triangleEdgeBaseline Q + (3 : ℝ) / 32 * lineMass)
    (hgt : triangleEdgeBaseline Q + ε < acc) :
    (32 : ℝ) / 3 * ε < lineMass := by
  linarith

theorem lineMass_ge_of_edgeAcceptance_ge_baseline
    (Q : ℕ)
    (lineMass acc ε : ℝ)
    (hacc :
      acc ≤ triangleEdgeBaseline Q + (3 : ℝ) / 32 * lineMass)
    (hgt : triangleEdgeBaseline Q + ε ≤ acc) :
    (32 : ℝ) / 3 * ε ≤ lineMass := by
  linarith

theorem exists_aligned_label_with_sq_mass_of_edgeAcceptance
    (σ : Equiv.Perm (Fin 3))
    (Q : ℕ)
    (mu mv : Fin 3 → ℝ)
    (acc ε : ℝ)
    (hmu : ∀ i : Fin 3, 0 ≤ mu i)
    (hmv : ∀ i : Fin 3, 0 ≤ mv i)
    (hmu_le_one : ∀ i : Fin 3, mu i ≤ 1)
    (hmv_le_one : ∀ i : Fin 3, mv i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hacc :
      acc ≤
        triangleEdgeBaseline Q
          + (3 : ℝ) / 32 * ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i)))
    (hgt : triangleEdgeBaseline Q + ε ≤ acc) :
    ∃ i : Fin 3,
      (((32 : ℝ) / 9) * ε) ^ 2 ≤ mu i ∧
      (((32 : ℝ) / 9) * ε) ^ 2 ≤ mv (σ i) := by
  have hsum :
      (32 : ℝ) / 3 * ε
        ≤
      ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i)) := by
    have :=
      lineMass_ge_of_edgeAcceptance_ge_baseline
        (Q := Q)
        (lineMass := ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i)))
        (acc := acc) (ε := ε) hacc hgt
    simpa using this
  obtain ⟨i, hiL, hiR⟩ :=
    exists_aligned_label_with_sq_mass
      (σ := σ) (mu := mu) (mv := mv) hmu hmv hmu_le_one hmv_le_one
      ((32 : ℝ) / 3 * ε) (mul_nonneg (by norm_num) hε_nonneg) hsum
  refine ⟨i, ?_, ?_⟩
  · convert hiL using 1
    ring
  · convert hiR using 1
    ring

end TriangleEdgeScalars

end

end UniqueGames.ConstantRegime
