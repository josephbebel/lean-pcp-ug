import Grassmann.BilinearForms.Fano.Affine.JointSelection

/-!
# Structure of the jointly selected affine Fano-plane crosses

This file applies the classification of restrictions to affine row lines
(`Cross.affineRowLineRestriction_constant_or_storedColumnParity_of_not_active`) to the jointly
selected crosses `fanoAffineJointSelectedPlaneCross`. A point `x` of the plane `n` is active when
the affine row line in the direction of the local coordinate of `x` is active for the selected
cross. Every plane has an inactive point, so at most two of its three points are active; at an
inactive point the overlap sketch is constant or a function of the parity along the stored column
direction of the cross; and a nonconstant parity sketch determines that direction uniquely.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The active points of the Fano plane `n` for its jointly selected cross: the points whose
local coordinate gives an active affine row line. -/
def fanoAffineJointActivePoints {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Finset (FanoPlanePoint n) :=
  Finset.univ.filter (fun x ↦
    (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
      (fanoPlanePointCoordinate n x))

/-- Every jointly selected plane cross has an inactive Fano incidence. -/
theorem exists_fanoAffineJoint_inactivePoint {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    ∃ x : FanoPlanePoint n,
      ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x) := by
  obtain ⟨d, hd⟩ :=
    (fanoAffineJointSelectedPlaneCross g localCross n).exists_inactive_affineRowLine
  refine ⟨fanoPlanePointCoordinateEquiv n d, ?_⟩
  have hcoordinate :
      fanoPlanePointCoordinate n (fanoPlanePointCoordinateEquiv n d) = d :=
    (fanoPlanePointCoordinateEquiv n).left_inv d
  rw [hcoordinate]
  exact hd

/-- At most two of the three points of a Fano plane are active for its jointly selected cross. -/
theorem card_fanoAffineJointActivePoints_le_two {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    (fanoAffineJointActivePoints g localCross n).card ≤ 2 := by
  obtain ⟨x, hx⟩ := exists_fanoAffineJoint_inactivePoint g localCross n
  let active : FanoPlanePoint n → Prop := fun y ↦
    (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
      (fanoPlanePointCoordinate n y)
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (FanoPlanePoint n))) (p := active)
  have hinactiveCard : 1 ≤
      (Finset.univ.filter (fun y : FanoPlanePoint n ↦ ¬active y)).card := by
    rw [Finset.one_le_card]
    exact ⟨x, by simp [active, hx]⟩
  have htotal : (Finset.univ : Finset (FanoPlanePoint n)).card = 3 :=
    card_fanoPlanePoint n
  change (Finset.univ.filter active).card ≤ 2
  rw [htotal] at hpartition
  omega

/-- At an inactive point, the overlap sketch of a jointly selected plane cross is constant or a
function of the parity along the stored column direction of that cross. -/
theorem fanoAffineJointSelectedPlaneOverlap_inactiveClassification {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (hinactive :
      ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x)) :
    IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) ∨
      (fanoAffineJointSelectedPlaneCross g localCross n).IsStoredColumnParityRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) := by
  have hclassification :=
    Cross.affineRowLineRestriction_constant_or_storedColumnParity_of_not_active
      (fanoAffineJointSelectedPlaneCross g localCross n)
      (fanoAffineJointSelectedPlaneCoordinate g localCross n)
      (fanoPlanePointCoordinate n x) hinactive
  have hoverlap : fanoAffineJointSelectedPlaneOverlapSketch g localCross n x =
      (fanoAffineJointSelectedPlaneCross g localCross n).affineRowLineRestriction
        (fanoAffineJointSelectedPlaneCoordinate g localCross n)
        (fanoPlanePointCoordinate n x) := by
    rfl
  rw [hoverlap]
  exact hclassification

/-- At every point of a Fano plane, the jointly selected cross is active, or its overlap sketch
is constant, or a function of the parity along its stored column direction. -/
theorem fanoAffineJointSelectedPlaneOverlap_classification {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x) ∨
      IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) ∨
      (fanoAffineJointSelectedPlaneCross g localCross n).IsStoredColumnParityRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) := by
  by_cases hactive :
      (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x)
  · exact Or.inl hactive
  · exact Or.inr
      (fanoAffineJointSelectedPlaneOverlap_inactiveClassification
        g localCross n x hactive)

/-- If a nonconstant one-row sign function is a parity sketch along the stored column direction
of both `G` and `H`, then `G` and `H` have the same column direction. -/
theorem storedColumnDirections_eq_of_common_nonconstantParitySketch
    {p r q : ℕ} (G : Cross p q) (H : Cross r q) (f : FanoRowSketch q)
    (hG : G.IsStoredColumnParityRowSketch f)
    (hH : H.IsStoredColumnParityRowSketch f)
    (hnonconstant : ¬IsConstantRowSketch f) :
    ∃ v : NonzeroVector q,
      G.columnDirection? = some v ∧ H.columnDirection? = some v := by
  obtain ⟨v, hvDirection, profileV, hprofileV⟩ := hG
  obtain ⟨w, hwDirection, profileW, hprofileW⟩ := hH
  have hprofileVNe : profileV 0 ≠ profileV 1 := by
    intro heq
    apply hnonconstant
    refine ⟨profileV 0, ?_⟩
    intro z
    rw [hprofileV]
    rcases f2_eq_zero_or_one (dotProduct z v.1) with hzero | hone
    · rw [hzero]
    · rw [hone, ← heq]
  have hprofileWNe : profileW 0 ≠ profileW 1 := by
    intro heq
    apply hnonconstant
    refine ⟨profileW 0, ?_⟩
    intro z
    rw [hprofileW]
    rcases f2_eq_zero_or_one (dotProduct z w.1) with hzero | hone
    · rw [hzero]
    · rw [hone, ← heq]
  have hzero : profileV 0 = profileW 0 := by
    calc
      profileV 0 = f 0 := by
        rw [hprofileV]
        simp
      _ = profileW 0 := by
        rw [hprofileW]
        simp
  have hvw : v = w := by
    apply Subtype.ext
    funext i
    let z : Fin q → F2 := Pi.single i 1
    have heval : profileV (v.1 i) = profileW (w.1 i) := by
      calc
        profileV (v.1 i) = f z := by
          rw [hprofileV]
          simp [z]
        _ = profileW (w.1 i) := by
          rw [hprofileW]
          simp [z]
    rcases f2_eq_zero_or_one (v.1 i) with hvZero | hvOne <;>
      rcases f2_eq_zero_or_one (w.1 i) with hwZero | hwOne
    · rw [hvZero, hwZero]
    · exfalso
      rw [hvZero, hwOne] at heval
      exact hprofileWNe (hzero.symm.trans heval)
    · exfalso
      rw [hvOne, hwZero] at heval
      exact hprofileVNe (heval.trans hzero.symm).symm
    · rw [hvOne, hwOne]
  subst w
  exact ⟨v, hvDirection, hwDirection⟩

end
end Grassmann.BilinearForms
