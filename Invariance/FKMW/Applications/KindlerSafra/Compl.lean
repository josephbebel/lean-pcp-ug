import Invariance.FKMW.Applications.KindlerSafra.Half
import Slice.Johnson.DegreeProjComplement

/-!
# Complement symmetry for the Kindler–Safra statement

`S ↦ Sᶜ` identifies `Slice n r` with `Slice n (n - r)`, preserving averages, `±1`-valuedness, the
degree-`≤ k` condition, the high part `f^{>k}` and juntas.  Used to reduce `p > 1/2` to
`1 - p < 1/2`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability Slice

open scoped BigOperators

noncomputable section

section Compl

variable {n r : ℕ}

lemma avg_complFun_eq (hrn : r ≤ n) (g : Slice n r → ℝ) :
    avg (Slice.complFun (n := n) (m := r) hrn g) = avg g := by
  classical
  have hsum : ∑ T : Slice n (n - r), Slice.complFun (n := n) (m := r) hrn g T = ∑ S, g S := by
    refine (Fintype.sum_equiv (Slice.complEquiv (n := n) (m := r) hrn).symm _ _ ?_)
    intro T
    rfl
  have hcard : Fintype.card (Slice n (n - r)) = Fintype.card (Slice n r) :=
    (Fintype.card_congr (Slice.complEquiv (n := n) (m := r) hrn)).symm
  unfold avg
  rw [hsum, hcard]

lemma sliceNormSq_complFun (hrn : r ≤ n) (g : Slice n r → ℝ) :
    sliceNormSq (Slice.complFun (n := n) (m := r) hrn g) = sliceNormSq g := by
  unfold sliceNormSq
  have := avg_complFun_eq hrn (fun S => g S ^ 2)
  exact this

lemma complFun_injective (hrn : r ≤ n) {g₁ g₂ : Slice n r → ℝ}
    (h : Slice.complFun (n := n) (m := r) hrn g₁ = Slice.complFun (n := n) (m := r) hrn g₂) :
    g₁ = g₂ := by
  funext S
  have := congrFun h (Slice.compl S)
  simpa [Slice.complFun, Slice.complInv_compl] using this

lemma lowPart_complFun (hrn : r ≤ n) (k : ℕ) (f : Slice n r → ℝ) :
    lowPart k (Slice.complFun (n := n) (m := r) hrn f) =
      Slice.complFun (n := n) (m := r) hrn (lowPart k f) := by
  funext T
  simp only [lowPart, Slice.complFun]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := congrFun (Johnson.degreeProj_complFun (n := n) (k := r) hrn s f) T
  simpa [Slice.complFun] using this

lemma highPart_complFun (hrn : r ≤ n) (k : ℕ) (f : Slice n r → ℝ) :
    highPart k (Slice.complFun (n := n) (m := r) hrn f) =
      Slice.complFun (n := n) (m := r) hrn (highPart k f) := by
  funext T
  simp only [highPart, Slice.complFun]
  have := congrFun (lowPart_complFun hrn k f) T
  simp only [Slice.complFun] at this
  rw [this]

lemma hasDegreeAtMost_of_complFun (hrn : r ≤ n) {k : ℕ} {h : Slice n r → ℝ}
    (hh : HasDegreeAtMost k (Slice.complFun (n := n) (m := r) hrn h)) : HasDegreeAtMost k h := by
  intro s hs
  have h1 := hh s hs
  rw [Johnson.degreeProj_complFun (n := n) (k := r) hrn s h] at h1
  have h0 : Slice.complFun (n := n) (m := r) hrn (0 : Slice n r → ℝ) = 0 := rfl
  exact complFun_injective hrn (h1.trans h0.symm)

lemma sliceCompl_smul (σ : Equiv.Perm (Fin n)) (S : Slice n r) :
    Slice.compl (σ • S) = σ • Slice.compl S := by
  apply Subtype.ext
  ext a
  simp [Slice.compl, smul_eq_permOnSlice, permOnSlice_mem]

end Compl

end

end Applications

end

end Invariance.FKMW
