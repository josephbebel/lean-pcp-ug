import Grassmann.BilinearForms.Fano.Affine.GlobalRowPattern

/-!
# Quantitative separation of global affine Fano row patterns

A row normal `a ≠ 0` in `F₂³` pairs to one with exactly four of the seven nonzero vectors, so by
Fano incidence double counting it is active on a `4/7` fraction of the plane-point incidences
(`fanoGlobalRowActiveIncidenceRate_eq_four_sevenths`). Two distinct normals `a, b` disagree
exactly where `a + b` is active, so their incidence patterns also differ on a `4/7` fraction
(`fanoGlobalRowPatternDisagreementRate_eq_four_sevenths`). This gap is used to round
approximately consistent local active patterns to one global row normal.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The nonzero vectors `x ∈ F₂³` with `⟨a, x⟩ = 1`. -/
def fanoGlobalRowActiveVectors (a : NonzeroVector 3) :
    Finset (NonzeroVector 3) :=
  Finset.univ.filter (fun x ↦ dotProduct a.1 x.1 = 1)

/-- Exactly four of the seven nonzero vectors pair to one with a fixed nonzero normal. -/
theorem card_fanoGlobalRowActiveVectors (a : NonzeroVector 3) :
    (fanoGlobalRowActiveVectors a).card = 4 := by
  let inactive := Finset.univ.filter (fun x : NonzeroVector 3 ↦
    dotProduct a.1 x.1 = 0)
  have hinactiveCard : inactive.card = 3 := by
    have hcard : inactive.card =
        (Finset.univ : Finset (FanoPlanePoint a)).card := by
      apply Finset.card_bij (fun x hx ↦
        (⟨x, (mem_fanoPlane_iff a x.1).mpr
          (Finset.mem_filter.mp hx).2⟩ : FanoPlanePoint a))
      · intro x hx
        exact Finset.mem_univ _
      · intro x hx y hy hxy
        exact congrArg Subtype.val hxy
      · intro x hx
        refine ⟨x.1, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (mem_fanoPlane_iff a x.1.1).mp x.2⟩
        · apply Subtype.ext
          rfl
    rw [hcard, Finset.card_univ, card_fanoPlanePoint]
  have hnotActive :
      Finset.univ.filter (fun x : NonzeroVector 3 ↦
        ¬dotProduct a.1 x.1 = 1) = inactive := by
    ext x
    simp only [inactive, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hnotOne
      exact (f2_eq_zero_or_one (dotProduct a.1 x.1)).resolve_right hnotOne
    · intro hzero hone
      exact zero_ne_one (hzero.symm.trans hone)
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (NonzeroVector 3)))
    (p := fun x ↦ dotProduct a.1 x.1 = 1)
  rw [hnotActive] at hpartition
  have htotal : (Finset.univ : Finset (NonzeroVector 3)).card = 7 := by
    rw [Finset.card_univ, card_nonzeroVector_three]
  change (Finset.univ.filter (fun x : NonzeroVector 3 ↦
    dotProduct a.1 x.1 = 1)).card = 4
  omega

/-- Density, over Fano planes `n` and then points `x` of `n`, of the incidences with
`⟨a, x⟩ = 1`. -/
def fanoGlobalRowActiveIncidenceRate (a : NonzeroVector 3) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if dotProduct a.1 x.1.1 = 1 then 1 else 0))

/-- A nonzero normal is active on exactly `4/7` of the Fano plane-point incidences. -/
theorem fanoGlobalRowActiveIncidenceRate_eq_four_sevenths
    (a : NonzeroVector 3) :
    fanoGlobalRowActiveIncidenceRate a = (4 : ℝ) / 7 := by
  unfold fanoGlobalRowActiveIncidenceRate
  let indicator : NonzeroVector 3 → ℝ := fun x ↦
    if dotProduct a.1 x.1 = 1 then 1 else 0
  change Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦ indicator x.1)) = (4 : ℝ) / 7
  rw [avg_avg_fanoPlanePoint_eq_avg]
  unfold indicator
  unfold Probability.avg
  rw [card_nonzeroVector_three, Finset.sum_boole]
  change ((fanoGlobalRowActiveVectors a).card : ℝ) / 7 = (4 : ℝ) / 7
  rw [card_fanoGlobalRowActiveVectors]
  norm_num

/-- If the selected cross of plane `n` has as row direction the restriction of `a ≠ n`, a point
`x` of `n` is active iff `⟨a, x⟩ = 1`. -/
theorem mem_fanoAffineJointActivePoints_iff_globalRowActive
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n a : NonzeroVector 3) (hna : n ≠ a)
    (hrow : (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? =
      some (fanoPlaneRestrictedRowDirection n a hna))
    (x : FanoPlanePoint n) :
    x ∈ fanoAffineJointActivePoints g localCross n ↔
      dotProduct a.1 x.1.1 = 1 := by
  simp only [fanoAffineJointActivePoints, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rw [Cross.affineRowLineActive_iff_ne_perpendicular_of_rowDirection
    (hrow := hrow)]
  rw [← dotProduct_eq_one_iff_ne_perpendicularTwoVector]
  change dotProduct (fanoPlaneRestrictedRowNormal n a)
      (fanoPlanePointCoordinate n x).1 = 1 ↔
    dotProduct a.1 x.1.1 = 1
  rw [dotProduct_fanoPlaneRestrictedRowNormal]
  have hcoordinate :
      fanoPlaneCoordinateEmbedding n (fanoPlanePointCoordinate n x).1 = x.1.1 := by
    have hright := (fanoPlanePointCoordinateEquiv n).right_inv x
    have hval := congrArg (fun y : FanoPlanePoint n ↦ y.1.1) hright
    exact (fanoPlanePointCoordinateEquiv_val n
      (fanoPlanePointCoordinate n x)).symm.trans hval
  rw [hcoordinate]

/-- The sum `a + b` of two distinct nonzero normals, as a nonzero vector. -/
def fanoNormalSum (a b : NonzeroVector 3) (hab : a ≠ b) :
    NonzeroVector 3 :=
  ⟨a.1 + b.1, by
    intro hzero
    apply hab
    apply Subtype.ext
    funext i
    have hi := congrFun hzero i
    change a.1 i + b.1 i = 0 at hi
    exact (f2_add_eq_zero_iff_eq _ _).mp hi⟩

/-- For distinct normals `a, b`, the conditions `⟨a, x⟩ = 1` and `⟨b, x⟩ = 1` differ iff
`⟨a + b, x⟩ = 1`. -/
theorem fanoGlobalRowActive_ne_iff_sum_active
    (a b : NonzeroVector 3) (hab : a ≠ b) (x : NonzeroVector 3) :
    (dotProduct a.1 x.1 = 1) ≠ (dotProduct b.1 x.1 = 1) ↔
      dotProduct (fanoNormalSum a b hab).1 x.1 = 1 := by
  have hsum : dotProduct (a.1 + b.1) x.1 =
      dotProduct a.1 x.1 + dotProduct b.1 x.1 := by
    rw [dotProduct_comm (a.1 + b.1) x.1, dotProduct_add,
      dotProduct_comm x.1 a.1, dotProduct_comm x.1 b.1]
  change (dotProduct a.1 x.1 = 1) ≠ (dotProduct b.1 x.1 = 1) ↔
    dotProduct (a.1 + b.1) x.1 = 1
  rw [hsum]
  rcases f2_eq_zero_or_one (dotProduct a.1 x.1) with ha | ha <;>
    rcases f2_eq_zero_or_one (dotProduct b.1 x.1) with hb | hb <;>
    simp [ha, hb]

/-- Density, over Fano planes `n` and then points `x` of `n`, of the incidences at which
`⟨a, x⟩ = 1` and `⟨b, x⟩ = 1` differ. -/
def fanoGlobalRowPatternDisagreementRate
    (a b : NonzeroVector 3) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if (dotProduct a.1 x.1.1 = 1) ≠ (dotProduct b.1 x.1.1 = 1)
      then 1 else 0))

/-- Two distinct nonzero normals have active patterns that differ on exactly `4/7` of the Fano
plane-point incidences. -/
theorem fanoGlobalRowPatternDisagreementRate_eq_four_sevenths
    (a b : NonzeroVector 3) (hab : a ≠ b) :
    fanoGlobalRowPatternDisagreementRate a b = (4 : ℝ) / 7 := by
  unfold fanoGlobalRowPatternDisagreementRate
  simp_rw [fanoGlobalRowActive_ne_iff_sum_active a b hab]
  exact fanoGlobalRowActiveIncidenceRate_eq_four_sevenths
    (fanoNormalSum a b hab)

end
end Grassmann.BilinearForms
