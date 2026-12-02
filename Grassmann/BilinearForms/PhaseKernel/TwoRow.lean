import Grassmann.BilinearForms.Phase.CompatibleRounding
import Grassmann.BilinearForms.Phase.TopDerivative

/-!
# The complete phase kernel in row width two

In two row dimensions there are exactly three nonzero ruling directions.  For a
degree-zero phase system, the flat equations for the two coordinate normals force all
three ruling phases to be determined by one binary character.  Consequently the complete
phase kernel has codimension at most one, without invoking a lower-width robust theorem.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The first coordinate direction in `F₂²`. -/
def twoRowFirst : NonzeroVector 2 :=
  ⟨fun i ↦ if i = 0 then 1 else 0, by
    intro h
    have h0 := congrFun h 0
    simp at h0⟩

/-- The second coordinate direction in `F₂²`. -/
def twoRowSecond : NonzeroVector 2 :=
  ⟨fun i ↦ if i = 1 then 1 else 0, by
    intro h
    have h1 := congrFun h 1
    simp at h1⟩

/-- The diagonal direction in `F₂²`. -/
def twoRowDiagonal : NonzeroVector 2 :=
  ⟨fun _ ↦ 1, by
    intro h
    have h0 := congrFun h 0
    simp at h0⟩

/-- The three named directions exhaust the nonzero vectors in `F₂²`. -/
theorem twoRow_nonzeroVector_classification (r : NonzeroVector 2) :
    r = twoRowFirst ∨ r = twoRowSecond ∨ r = twoRowDiagonal := by
  rcases f2_eq_zero_or_one (r.1 0) with h0 | h0 <;>
    rcases f2_eq_zero_or_one (r.1 1) with h1 | h1
  · exfalso
    apply r.2
    funext i
    fin_cases i <;> assumption
  · right
    left
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [twoRowSecond, h0, h1]
  · left
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [twoRowFirst, h0, h1]
  · right
    right
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [twoRowDiagonal, h0, h1]

/-- The first coordinate normal activates the first and diagonal rulings. -/
theorem activeRowRulings_twoRowFirst :
    activeRowRulings twoRowFirst.1 = {twoRowFirst, twoRowDiagonal} := by
  decide

/-- The second coordinate normal activates the second and diagonal rulings. -/
theorem activeRowRulings_twoRowSecond :
    activeRowRulings twoRowSecond.1 = {twoRowSecond, twoRowDiagonal} := by
  decide

/-- A degree-zero flat phase system in row width two has complete phase-kernel
codimension at most one.  The first ruling phase supplies the controlling binary
functional; the two flat equations force the diagonal and second ruling phases to vanish
on its kernel. -/
theorem finrank_quotient_completePhaseKernel_le_one_two_of_degree_zero_flat
    {q : ℕ} (Phi : PhaseSystem 2 q)
    (hdegree : ∀ r t, PhaseDegreeAtMost 0 (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector 2, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1) :
    Module.finrank F2
      ((Fin q → F2) ⧸ completePhaseKernel Phi hzero hcocycle) ≤ 1 := by
  have hconstant : ∀ r t z, Phi r t z = Phi r t 0 := by
    intro r t z
    obtain ⟨c, hc⟩ := (phaseDegreeAtMost_zero_iff_const (Phi r t)).mp
      (hdegree r t)
    rw [congrFun hc z, congrFun hc 0]
  let E := constantPhaseCocycleLinearMap Phi hzero hcocycle hconstant
  let ell : (Fin q → F2) →ₗ[F2] F2 := (LinearMap.proj twoRowFirst).comp E
  apply finrank_quotient_le_one_of_ker_le_binaryFunctional
    (completePhaseKernel Phi hzero hcocycle) ell
  intro t ht
  have hbit : binaryCircleBit (Phi twoRowFirst t 0) = 0 := by
    have hell : ell t = 0 := (LinearMap.mem_ker).mp ht
    change E t twoRowFirst = 0 at hell
    exact hell
  have hfirst : Phi twoRowFirst t 0 = 1 := by
    rcases constantPhaseCocycle_value_eq_one_or_neg_one
        Phi hzero hcocycle hconstant twoRowFirst t 0 with hone | hneg
    · exact hone
    · rw [hneg, binaryCircleBit_neg_one] at hbit
      exact False.elim (one_ne_zero hbit)
  have hdiagonal : Phi twoRowDiagonal t 0 = 1 := by
    have h := hflat twoRowFirst t (0 : MatrixSpace 2 q)
    unfold phaseSystemFlatProduct at h
    rw [activeRowRulings_twoRowFirst] at h
    simp [hconstant, hfirst] at h
    exact h
  have hsecond : Phi twoRowSecond t 0 = 1 := by
    have h := hflat twoRowSecond t (0 : MatrixSpace 2 q)
    have hne : twoRowSecond ≠ twoRowDiagonal := by decide
    unfold phaseSystemFlatProduct at h
    rw [activeRowRulings_twoRowSecond] at h
    simp [hconstant, hdiagonal, hne] at h
    exact h
  change ∀ r z, Phi r t z = 1
  intro r z
  rcases twoRow_nonzeroVector_classification r with hr | hr | hr
  · subst r
    rw [hconstant, hfirst]
  · subst r
    rw [hconstant, hsecond]
  · subst r
    rw [hconstant, hdiagonal]

end
end Grassmann.BilinearForms
