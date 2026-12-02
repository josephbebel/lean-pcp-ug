import Grassmann.BilinearForms.Cross.FourierLowerBound
import Grassmann.BilinearForms.MainTheorem

/-!
# Fixed-width generalized-cross stability modulus

This file derives the modulus formulation of the robust generalized-cross theorem
(`robustGeneralizedCross`) from its ε–δ form.  For a fixed row width `p`, the modulus
`fixedWidthGeneralizedCrossModulus p ε` is the supremum, over all column widths `q` and all
functions `g` on `p × q` matrices whose high-rank Fourier tail is at most `ε`, of the distance from
`g` to the class of generalized crosses.  It tends to zero as `ε → 0⁺`
(`tendsto_fixedWidthGeneralizedCrossModulus_zero`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Distance to the generalized-cross class is bounded by the error of every
particular generalized cross. -/
theorem generalizedCrossDistance_le_hammingDistance {p q : ℕ}
    (g : MatrixSpace p q → Sign) (G : Cross p q) :
    generalizedCrossDistance g ≤ hammingDistance g (fun T ↦ G T) := by
  unfold generalizedCrossDistance
  apply csInf_le (generalizedCrossDistance_wellFounded g).2
  exact ⟨G, rfl⟩

/-- Distance to the generalized-cross class is nonnegative. -/
theorem generalizedCrossDistance_nonneg {p q : ℕ} (g : MatrixSpace p q → Sign) :
    0 ≤ generalizedCrossDistance g := by
  unfold generalizedCrossDistance
  obtain ⟨herrorsNonempty, herrorsBdd⟩ := generalizedCrossDistance_wellFounded g
  rw [le_csInf_iff herrorsBdd herrorsNonempty]
  intro d hd
  rcases hd with ⟨G, rfl⟩
  exact hammingDistance_nonneg g (fun T ↦ G T)

/-- Distance to the generalized-cross class is at most one. -/
theorem generalizedCrossDistance_le_one {p q : ℕ} (g : MatrixSpace p q → Sign) :
    generalizedCrossDistance g ≤ 1 := by
  let positive : Sign := ⟨1, by right; rfl⟩
  let G : Cross p q := Cross.rowSketch 0 (fun _ ↦ positive)
  exact (generalizedCrossDistance_le_hammingDistance g G).trans
    (hammingDistance_le_one g (fun T ↦ G T))

/-- The distances to the generalized-cross class of all functions on `p × q` matrices (any `q`)
whose high-rank Fourier tail is at most `epsilon`, with zero adjoined so the set is nonempty for
every real `epsilon`. -/
def fixedWidthCrossErrorSet (p : ℕ) (epsilon : ℝ) : Set ℝ :=
  {d | d = 0 ∨ ∃ (q : ℕ) (g : MatrixSpace p q → Sign),
    highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon ∧ d = generalizedCrossDistance g}

/-- The fixed-width error set is always nonempty and bounded above by one. -/
theorem fixedWidthCrossErrorSet_wellFounded (p : ℕ) (epsilon : ℝ) :
    (fixedWidthCrossErrorSet p epsilon).Nonempty ∧
      BddAbove (fixedWidthCrossErrorSet p epsilon) := by
  constructor
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, ?_⟩
    intro d hd
    rcases hd with hzero | ⟨q, g, _htail, hd⟩
    · rw [hzero]
      norm_num
    · rw [hd]
      exact generalizedCrossDistance_le_one g

/-- The stability modulus at fixed row width `p`: the supremum of `fixedWidthCrossErrorSet p ε`,
that is, the worst distance to the generalized-cross class among all functions with high-rank
Fourier tail at most `ε`. -/
def fixedWidthGeneralizedCrossModulus (p : ℕ) (epsilon : ℝ) : ℝ :=
  sSup (fixedWidthCrossErrorSet p epsilon)

/-- The fixed-width modulus is nonnegative. -/
theorem fixedWidthGeneralizedCrossModulus_nonneg (p : ℕ) (epsilon : ℝ) :
    0 ≤ fixedWidthGeneralizedCrossModulus p epsilon := by
  unfold fixedWidthGeneralizedCrossModulus
  apply le_csSup (fixedWidthCrossErrorSet_wellFounded p epsilon).2
  exact Or.inl rfl

/-- The distance of every function to the generalized-cross class is at most the fixed-width
modulus at any upper bound `epsilon` for its high-rank Fourier tail. -/
theorem generalizedCrossDistance_le_fixedWidthGeneralizedCrossModulus
    (p q : ℕ) (g : MatrixSpace p q → Sign) (epsilon : ℝ)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon) :
    generalizedCrossDistance g ≤ fixedWidthGeneralizedCrossModulus p epsilon := by
  unfold fixedWidthGeneralizedCrossModulus
  apply le_csSup (fixedWidthCrossErrorSet_wellFounded p epsilon).2
  exact Or.inr ⟨q, g, htail, rfl⟩

/-- Increasing the bound on the Fourier tail can only enlarge the fixed-width error set. -/
theorem fixedWidthCrossErrorSet_mono {p : ℕ} {epsilon epsilon' : ℝ}
    (hepsilon : epsilon ≤ epsilon') :
    fixedWidthCrossErrorSet p epsilon ⊆ fixedWidthCrossErrorSet p epsilon' := by
  intro d hd
  rcases hd with hzero | ⟨q, g, htail, hd⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨q, g, htail.trans hepsilon, hd⟩

/-- The fixed-width modulus is monotone in the bound on the Fourier tail. -/
theorem fixedWidthGeneralizedCrossModulus_mono (p : ℕ) :
    Monotone (fixedWidthGeneralizedCrossModulus p) := by
  intro epsilon epsilon' hepsilon
  unfold fixedWidthGeneralizedCrossModulus
  rw [csSup_le_iff (fixedWidthCrossErrorSet_wellFounded p epsilon).2
    (fixedWidthCrossErrorSet_wellFounded p epsilon).1]
  intro d hd
  apply le_csSup (fixedWidthCrossErrorSet_wellFounded p epsilon').2
  exact fixedWidthCrossErrorSet_mono hepsilon hd

/-- The fixed-width modulus is universally bounded by one. -/
theorem fixedWidthGeneralizedCrossModulus_le_one (p : ℕ) (epsilon : ℝ) :
    fixedWidthGeneralizedCrossModulus p epsilon ≤ 1 := by
  unfold fixedWidthGeneralizedCrossModulus
  rw [csSup_le_iff (fixedWidthCrossErrorSet_wellFounded p epsilon).2
    (fixedWidthCrossErrorSet_wellFounded p epsilon).1]
  intro d hd
  rcases hd with hzero | ⟨q, g, _htail, hd⟩
  · rw [hzero]
    norm_num
  · rw [hd]
    exact generalizedCrossDistance_le_one g

/-- ε–δ form of the convergence of the fixed-width modulus to zero: for `1 ≤ p` and every
`target > 0` there is `η > 0` with modulus below `target` for all `0 ≤ ε < η`.  This follows
from `robustGeneralizedCross`. -/
theorem exists_fixedWidthGeneralizedCrossModulus_threshold
    (p : ℕ) (hp : 1 ≤ p) (target : ℝ) (htarget : 0 < target) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ epsilon : ℝ, 0 ≤ epsilon → epsilon < eta →
      fixedWidthGeneralizedCrossModulus p epsilon < target := by
  obtain ⟨eta, heta, hrobust⟩ :=
    robustGeneralizedCross p hp (target / 2) (half_pos htarget)
  refine ⟨eta, heta, ?_⟩
  intro epsilon _hepsilon hsmall
  have hmodulus : fixedWidthGeneralizedCrossModulus p epsilon ≤ target / 2 := by
    unfold fixedWidthGeneralizedCrossModulus
    rw [csSup_le_iff (fixedWidthCrossErrorSet_wellFounded p epsilon).2
      (fixedWidthCrossErrorSet_wellFounded p epsilon).1]
    intro d hd
    rcases hd with hzero | ⟨q, g, htail, hd⟩
    · rw [hzero]
      linarith
    · rw [hd]
      obtain ⟨G, hG⟩ := hrobust q g (htail.trans_lt hsmall)
      exact (generalizedCrossDistance_le_hammingDistance g G).trans hG.le
  linarith

/-- Modulus formulation of the robust theorem: for every row width `p ≥ 1`, the worst
generalized-cross approximation error tends to zero as the high-rank Fourier tail tends to `0⁺`.
-/
theorem tendsto_fixedWidthGeneralizedCrossModulus_zero
    (p : ℕ) (hp : 1 ≤ p) :
    Filter.Tendsto (fixedWidthGeneralizedCrossModulus p)
      (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro target htarget
  obtain ⟨eta, heta, hmodulus⟩ :=
    exists_fixedWidthGeneralizedCrossModulus_threshold p hp target htarget
  refine ⟨eta, heta, ?_⟩
  intro epsilon hepsilon hdistance
  have hepsilonNonneg : 0 ≤ epsilon := hepsilon
  have hepsilonSmall : epsilon < eta := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hepsilonNonneg] at hdistance
    exact hdistance
  have hsmall := hmodulus epsilon hepsilonNonneg hepsilonSmall
  have hnonneg := fixedWidthGeneralizedCrossModulus_nonneg p epsilon
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hsmall

end
end Grassmann.BilinearForms
