import Grassmann.BilinearForms.Cross.FourierLowerBound
import Grassmann.BilinearForms.Cross.TransposeInduction

/-!
# Transposition symmetry of generalized-cross distance

Transposition identifies the sets of Hamming distances from `g` to generalized crosses in the two
matrix orientations, so `generalizedCrossDistance` is invariant under transposition.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Transposition identifies the attainable generalized-cross approximation
errors in the two matrix orientations. -/
theorem range_hammingDistance_cross_transpose {p q : ℕ}
    (g : MatrixSpace p q → Sign) :
    Set.range (fun H : Cross q p ↦
        hammingDistance (fun T : MatrixSpace q p ↦ g T.transpose) (fun T ↦ H T)) =
      Set.range (fun G : Cross p q ↦ hammingDistance g (fun T ↦ G T)) := by
  ext d
  constructor
  · rintro ⟨H, rfl⟩
    refine ⟨H.transpose, ?_⟩
    have hdistance := hammingDistance_transpose_cross g H.transpose
    simp at hdistance
    change hammingDistance g (fun T ↦ H.transpose T) =
      hammingDistance (fun T : MatrixSpace q p ↦ g T.transpose) (fun T ↦ H T)
    rw [show (fun T ↦ H.transpose T) = fun T ↦ H T.transpose by
      funext T
      simp]
    exact hdistance.symm
  · rintro ⟨G, rfl⟩
    refine ⟨G.transpose, ?_⟩
    exact hammingDistance_transpose_cross g G

/-- Distance to the generalized-cross class is invariant under matrix transposition. -/
@[simp] theorem generalizedCrossDistance_transpose {p q : ℕ}
    (g : MatrixSpace p q → Sign) :
    generalizedCrossDistance (fun T : MatrixSpace q p ↦ g T.transpose) =
      generalizedCrossDistance g := by
  unfold generalizedCrossDistance
  rw [range_hammingDistance_cross_transpose]

end
end Grassmann.BilinearForms
