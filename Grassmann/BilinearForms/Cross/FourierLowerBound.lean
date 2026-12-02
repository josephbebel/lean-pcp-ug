import Grassmann.BilinearForms.Cross.Distance
import Grassmann.BilinearForms.ProjectionFromTail

/-!
# Fourier lower bound for distance to generalized crosses

The rank-at-least-two Fourier mass `highRankTail g` of a sign function `g` on `F₂^{p×q}` is at
most four times its normalized Hamming distance to the class of generalized crosses
(`highRankTail_le_four_mul_generalizedCrossDistance`). This is the easy direction of the
stability theorem of "Dimension-Free Stability of Boolean Degree One on Binary Bilinear Forms
Graphs": a generalized cross has no Fourier mass at rank `≥ 2`, so orthogonal projection onto
those levels bounds the tail of `g` by `‖g - G‖₂² = 4 · dist(g, G)`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The normalized Hamming distance from a sign function to the class of generalized crosses,
the infimum of `hammingDistance g G` over all `G : Cross p q`. -/
def generalizedCrossDistance {p q : ℕ} (g : MatrixSpace p q → Sign) : ℝ :=
  sInf (Set.range fun G : Cross p q ↦ hammingDistance g (fun T ↦ G T))

/-- For a single generalized cross `G`, the rank-at-least-two Fourier mass of `g` is at most
`4 · hammingDistance g G`. -/
theorem highRankTail_le_four_mul_hammingDistance_cross
    {p q : ℕ} (g : MatrixSpace p q → Sign) (G : Cross p q) :
    highRankTail (fun T ↦ (g T : ℝ)) ≤
      4 * hammingDistance g (fun T ↦ G T) := by
  calc
    highRankTail (fun T ↦ (g T : ℝ)) ≤
        Probability.avg (fun T ↦ ((g T : ℝ) - (G T : ℝ)) ^ 2) :=
      highRankTail_le_avg_sq_sub_of_highRankTail_eq_zero
        (fun T ↦ (g T : ℝ)) (fun T ↦ (G T : ℝ)) G.highRankTail_eq_zero
    _ = 4 * hammingDistance g (fun T ↦ G T) :=
      avg_sq_sub_sign_eq_four_mul_hammingDistance g (fun T ↦ G T)

/-- The set of distances from `g` to generalized crosses is nonempty and bounded below by `0`,
so `generalizedCrossDistance g` is a well-defined infimum. -/
theorem generalizedCrossDistance_wellFounded {p q : ℕ}
    (g : MatrixSpace p q → Sign) :
    (Set.range fun G : Cross p q ↦ hammingDistance g (fun T ↦ G T)).Nonempty ∧
      BddBelow (Set.range fun G : Cross p q ↦ hammingDistance g (fun T ↦ G T)) := by
  let positive : Sign := ⟨1, by right; rfl⟩
  let G : Cross p q := Cross.rowSketch 0 (fun _ ↦ positive)
  constructor
  · exact ⟨hammingDistance g (fun T ↦ G T), ⟨G, rfl⟩⟩
  · refine ⟨0, ?_⟩
    rintro d ⟨H, rfl⟩
    exact hammingDistance_nonneg g (fun T ↦ H T)

/-- The rank-at-least-two Fourier mass of a sign function is at most four times its distance to
the generalized-cross class: `highRankTail g ≤ 4 · generalizedCrossDistance g`. -/
theorem highRankTail_le_four_mul_generalizedCrossDistance
    {p q : ℕ} (g : MatrixSpace p q → Sign) :
    highRankTail (fun T ↦ (g T : ℝ)) ≤ 4 * generalizedCrossDistance g := by
  let errors : Set ℝ :=
    Set.range fun G : Cross p q ↦ hammingDistance g (fun T ↦ G T)
  obtain ⟨herrorsNonempty, herrorsBdd⟩ := generalizedCrossDistance_wellFounded g
  have hlower : highRankTail (fun T ↦ (g T : ℝ)) / 4 ≤ sInf errors := by
    rw [le_csInf_iff herrorsBdd herrorsNonempty]
    intro d hd
    rcases hd with ⟨G, rfl⟩
    have hpointwise := highRankTail_le_four_mul_hammingDistance_cross g G
    linarith
  change highRankTail (fun T ↦ (g T : ℝ)) ≤ 4 * sInf errors
  linarith

end
end Grassmann.BilinearForms
