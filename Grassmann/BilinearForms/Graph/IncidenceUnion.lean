import Grassmann.BilinearForms.Graph.Geometry
import Grassmann.BilinearForms.Cross.Geometric

/-!
# Compatible finite-geometric incidence unions

This file proves the equivalence, from the paper "Boolean Degree-One Functions on Binary Bilinear
Forms Graphs", between the finite-geometric and the affine-fiber descriptions of generalized
crosses.  A compatible incidence union (`CompatibleIncidenceUnion`) selects hyperplanes with one
common left normal and outside points with one common right direction, such that no selected
point lies in a selected hyperplane.  Its sign indicator is a geometric generalized cross, and
in positive dimensions every geometric generalized cross arises this way
(`isCompatibleIncidenceUnion_iff_isGeometricGeneralizedCross`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The sign marking membership in a selected incidence class. -/
def incidenceSelectedSign : Sign := ⟨-1, Or.inl rfl⟩

/-- The sign marking nonmembership in the incidence union. -/
def incidenceUnselectedSign : Sign := ⟨1, Or.inr rfl⟩

theorem incidenceSelectedSign_ne_unselected :
    incidenceSelectedSign ≠ incidenceUnselectedSign := by
  intro h
  have hreal := congrArg Subtype.val h
  norm_num [incidenceSelectedSign, incidenceUnselectedSign] at hreal

/-- Every sign is either the selected or unselected incidence sign. -/
theorem sign_eq_incidenceSelected_or_unselected (s : Sign) :
    s = incidenceSelectedSign ∨ s = incidenceUnselectedSign := by
  rcases s.2 with h | h
  · left
    apply Subtype.ext
    exact h
  · right
    apply Subtype.ext
    exact h

/-- Boolean union of two incidence labels, encoded as a sign. -/
def incidenceUnionSign (a b : Sign) : Sign :=
  if a = incidenceSelectedSign ∨ b = incidenceSelectedSign then
    incidenceSelectedSign
  else
    incidenceUnselectedSign

theorem incidenceUnionSign_eq_left_of_right_ne_selected (a b : Sign)
    (hb : b ≠ incidenceSelectedSign) :
    incidenceUnionSign a b = a := by
  have hunselectedNe : incidenceUnselectedSign ≠ incidenceSelectedSign :=
    incidenceSelectedSign_ne_unselected.symm
  rcases sign_eq_incidenceSelected_or_unselected a with ha | ha
  · simp [incidenceUnionSign, ha]
  · simp [incidenceUnionSign, ha, hb, hunselectedNe]

theorem incidenceUnionSign_eq_right_of_left_ne_selected (a b : Sign)
    (ha : a ≠ incidenceSelectedSign) :
    incidenceUnionSign a b = b := by
  have hunselectedNe : incidenceUnselectedSign ≠ incidenceSelectedSign :=
    incidenceSelectedSign_ne_unselected.symm
  rcases sign_eq_incidenceSelected_or_unselected b with hb | hb
  · simp [incidenceUnionSign, hb]
  · simp [incidenceUnionSign, ha, hb, hunselectedNe]

/-- Over `F₂`, `a + b = 1` exactly when `a` is the bit opposite `b`. -/
theorem f2_add_eq_one_iff_eq_add_one (a b : F2) :
    a + b = 1 ↔ a = b + 1 := by
  have hone : (1 : F2) + 1 = 0 := by decide
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> simp [hone]

/-- The first coordinate vector supplies a canonical nonzero direction in every
positive-dimensional binary vector space. -/
def firstCoordinateNonzeroVector (n : ℕ) (hn : 1 ≤ n) : NonzeroVector n :=
  ⟨Pi.single ⟨0, hn⟩ 1, by
    intro hzero
    have hcoordinate := congrFun hzero ⟨0, hn⟩
    simp at hcoordinate⟩

/-- A selected value of an extended fiber label must lie on the original fiber. -/
theorem dotProduct_eq_of_extendDotFiberSign_eq_selected {n : ℕ}
    (v : Fin n → F2) (b : F2) (label : DotFiber v b → Sign)
    (z : Fin n → F2)
    (hselected : extendDotFiberSign v b label z = incidenceSelectedSign) :
    dotProduct v z = b := by
  by_contra hfiber
  have hunselected : incidenceUnselectedSign = incidenceSelectedSign := by
    simpa [extendDotFiberSign, hfiber, incidenceUnselectedSign] using hselected
  exact incidenceSelectedSign_ne_unselected hunselected.symm

/-- A compatible incidence union in the sense of Filmus and Ihringer, with common directions
`u = leftNormal` and `v = rightDirection`.  The label functions select the hyperplanes
`⟨u,x⟩ + ⟨w,y⟩ = 0` and the outside points `(c, v)` labelled `incidenceSelectedSign`; the field
`compatible` requires that no selected point lies in a selected hyperplane. -/
structure CompatibleIncidenceUnion (p q : ℕ) where
  leftNormal : NonzeroVector p
  rightDirection : NonzeroVector q
  hyperplaneLabel : BilinearRightSpace q → Sign
  pointLabel : BilinearLeftSpace p → Sign
  compatible : ∀ w c,
    hyperplaneLabel w = incidenceSelectedSign →
    pointLabel c = incidenceSelectedSign →
    (BilinearOutsidePoint.ambient
      ⟨c, rightDirection.1, rightDirection.2⟩) ∉
      (BilinearAmbientHyperplane.subspace ⟨leftNormal, w⟩)

namespace CompatibleIncidenceUnion

/-- The hyperplane atom with right coefficient `w`. -/
def hyperplane {p q : ℕ} (data : CompatibleIncidenceUnion p q)
    (w : BilinearRightSpace q) : BilinearAmbientHyperplane p q :=
  ⟨data.leftNormal, w⟩

/-- The outside point atom with left coordinate `c`. -/
def point {p q : ℕ} (data : CompatibleIncidenceUnion p q)
    (c : BilinearLeftSpace p) : BilinearOutsidePoint p q :=
  ⟨c, data.rightDirection.1, data.rightDirection.2⟩

/-- Literal membership in the union of the selected hyperplane- and point-incidence
classes. -/
def incidenceMember {p q : ℕ} (data : CompatibleIncidenceUnion p q)
    (T : MatrixSpace p q) : Prop :=
  (∃ w, data.hyperplaneLabel w = incidenceSelectedSign ∧
    bilinearMatrixGraph T ≤ (data.hyperplane w).subspace) ∨
  (∃ c, data.pointLabel c = incidenceSelectedSign ∧
    (data.point c).ambient ∈ bilinearMatrixGraph T)

/-- The sign indicator of a compatible geometric incidence union. -/
def eval {p q : ℕ} (data : CompatibleIncidenceUnion p q)
    (T : MatrixSpace p q) : Sign :=
  by
    classical
    exact if data.incidenceMember T then incidenceSelectedSign else incidenceUnselectedSign

/-- Hyperplane-incidence membership selects exactly the row-readout label. -/
theorem exists_selected_hyperplane_iff {p q : ℕ}
    (data : CompatibleIncidenceUnion p q) (T : MatrixSpace p q) :
    (∃ w, data.hyperplaneLabel w = incidenceSelectedSign ∧
      bilinearMatrixGraph T ≤ (data.hyperplane w).subspace) ↔
      data.hyperplaneLabel (rowReadout data.leftNormal.1 T) = incidenceSelectedSign := by
  constructor
  · rintro ⟨w, hw, hcontainment⟩
    have hrow := (BilinearAmbientHyperplane.bilinearMatrixGraph_le_subspace_iff
      (data.hyperplane w) T).1 hcontainment
    change rowReadout data.leftNormal.1 T = w at hrow
    rw [hrow]
    exact hw
  · intro hselected
    refine ⟨rowReadout data.leftNormal.1 T, hselected, ?_⟩
    exact (BilinearAmbientHyperplane.bilinearMatrixGraph_le_subspace_iff
      (data.hyperplane (rowReadout data.leftNormal.1 T)) T).2 rfl

/-- Point-incidence membership selects exactly the column-readout label. -/
theorem exists_selected_point_iff {p q : ℕ}
    (data : CompatibleIncidenceUnion p q) (T : MatrixSpace p q) :
    (∃ c, data.pointLabel c = incidenceSelectedSign ∧
      (data.point c).ambient ∈ bilinearMatrixGraph T) ↔
      data.pointLabel (columnReadout T data.rightDirection.1) = incidenceSelectedSign := by
  constructor
  · rintro ⟨c, hc, hincidence⟩
    have hcolumn := (BilinearOutsidePoint.ambient_mem_bilinearMatrixGraph_iff
      (data.point c) T).1 hincidence
    change columnReadout T data.rightDirection.1 = c at hcolumn
    rw [hcolumn]
    exact hc
  · intro hselected
    refine ⟨columnReadout T data.rightDirection.1, hselected, ?_⟩
    exact (BilinearOutsidePoint.ambient_mem_bilinearMatrixGraph_iff
      (data.point (columnReadout T data.rightDirection.1)) T).2 rfl

/-- The literal incidence union evaluates as the union of the row and column labels. -/
theorem eval_eq_incidenceUnionSign_readouts {p q : ℕ}
    (data : CompatibleIncidenceUnion p q) (T : MatrixSpace p q) :
    data.eval T = incidenceUnionSign
      (data.hyperplaneLabel (rowReadout data.leftNormal.1 T))
      (data.pointLabel (columnReadout T data.rightDirection.1)) := by
  unfold eval incidenceMember incidenceUnionSign
  rw [data.exists_selected_hyperplane_iff, data.exists_selected_point_iff]
  by_cases h :
      data.hyperplaneLabel (rowReadout data.leftNormal.1 T) = incidenceSelectedSign ∨
        data.pointLabel (columnReadout T data.rightDirection.1) = incidenceSelectedSign
  · simp [h]
  · simp [h]

/-- Geometric compatibility is the paper's bit equation
`⟨u,c⟩ + ⟨v,w⟩ = 1`. -/
theorem compatibility_bit_eq_one {p q : ℕ}
    (data : CompatibleIncidenceUnion p q) (w : BilinearRightSpace q)
    (c : BilinearLeftSpace p) (hw : data.hyperplaneLabel w = incidenceSelectedSign)
    (hc : data.pointLabel c = incidenceSelectedSign) :
    dotProduct data.leftNormal.1 c + dotProduct data.rightDirection.1 w = 1 := by
  have hnot := data.compatible w c hw hc
  have hne :
      dotProduct data.leftNormal.1 c + dotProduct data.rightDirection.1 w ≠ 0 := by
    intro hzero
    apply hnot
    change dotProduct data.leftNormal.1 c +
      dotProduct w data.rightDirection.1 = 0
    rw [dotProduct_comm w data.rightDirection.1]
    exact hzero
  rcases f2_eq_zero_or_one
      (dotProduct data.leftNormal.1 c + dotProduct data.rightDirection.1 w) with
    hzero | hone
  · exact (hne hzero).elim
  · exact hone

/-- Once both selected families are nonempty, compatibility puts all selected
hyperplanes and points in two opposite affine fibers. -/
theorem selected_atoms_lie_in_opposite_fibers {p q : ℕ}
    (data : CompatibleIncidenceUnion p q) (w₀ : BilinearRightSpace q)
    (c₀ : BilinearLeftSpace p) (hw₀ : data.hyperplaneLabel w₀ = incidenceSelectedSign)
    (hc₀ : data.pointLabel c₀ = incidenceSelectedSign) :
    (∀ w, data.hyperplaneLabel w = incidenceSelectedSign →
      dotProduct data.rightDirection.1 w = dotProduct data.rightDirection.1 w₀) ∧
    (∀ c, data.pointLabel c = incidenceSelectedSign →
      dotProduct data.leftNormal.1 c = dotProduct data.rightDirection.1 w₀ + 1) := by
  constructor
  · intro w hw
    have h := data.compatibility_bit_eq_one w c₀ hw hc₀
    have h₀ := data.compatibility_bit_eq_one w₀ c₀ hw₀ hc₀
    exact add_left_cancel (h.trans h₀.symm)
  · intro c hc
    exact (f2_add_eq_one_iff_eq_add_one _ _).1
      (data.compatibility_bit_eq_one w₀ c hw₀ hc)

/-- Every compatible incidence union is a geometric generalized cross. -/
theorem exists_geometricCross_eval_eq {p q : ℕ}
    (data : CompatibleIncidenceUnion p q) :
    ∃ G : GeometricCross p q, ∀ T, data.eval T = G T := by
  by_cases hhyperplane : ∃ w, data.hyperplaneLabel w = incidenceSelectedSign
  · by_cases hpoint : ∃ c, data.pointLabel c = incidenceSelectedSign
    · obtain ⟨w₀, hw₀⟩ := hhyperplane
      obtain ⟨c₀, hc₀⟩ := hpoint
      let sigma := dotProduct data.rightDirection.1 w₀
      obtain ⟨hhyperplaneFiber, hpointFiber⟩ :=
        data.selected_atoms_lie_in_opposite_fibers w₀ c₀ hw₀ hc₀
      let G : GeometricCross p q :=
        .mixedCross data.leftNormal.1 data.rightDirection.1 data.leftNormal.2
          data.rightDirection.2 sigma
          (fun w ↦ data.hyperplaneLabel w.1) (fun c ↦ data.pointLabel c.1)
      refine ⟨G, ?_⟩
      intro T
      rw [data.eval_eq_incidenceUnionSign_readouts]
      by_cases hbranch : dotProduct data.rightDirection.1
          (rowReadout data.leftNormal.1 T) = sigma
      · have hpointNot :
            data.pointLabel (columnReadout T data.rightDirection.1) ≠
              incidenceSelectedSign := by
          intro hc
          have hbit := hpointFiber _ hc
          have hshared := dotProduct_rowReadout_eq_dotProduct_columnReadout
            data.leftNormal.1 data.rightDirection.1 T
          rw [← hshared, hbranch] at hbit
          exact ((f2_eq_add_one_iff_ne sigma sigma).1 hbit) rfl
        rw [incidenceUnionSign_eq_left_of_right_ne_selected _ _ hpointNot]
        simp [G, GeometricCross.eval, hbranch]
      · have hhyperplaneNot :
            data.hyperplaneLabel (rowReadout data.leftNormal.1 T) ≠
              incidenceSelectedSign := by
          intro hw
          exact hbranch (hhyperplaneFiber _ hw)
        rw [incidenceUnionSign_eq_right_of_left_ne_selected _ _ hhyperplaneNot]
        simp [G, GeometricCross.eval, hbranch]
    · let G : GeometricCross p q :=
        .rowSketch data.leftNormal.1 data.hyperplaneLabel
      refine ⟨G, ?_⟩
      intro T
      rw [data.eval_eq_incidenceUnionSign_readouts]
      have hpointNot :
          data.pointLabel (columnReadout T data.rightDirection.1) ≠
            incidenceSelectedSign := by
        intro hc
        exact hpoint ⟨_, hc⟩
      rw [incidenceUnionSign_eq_left_of_right_ne_selected _ _ hpointNot]
      rfl
  · let G : GeometricCross p q :=
      .columnSketch data.rightDirection.1 data.pointLabel
    refine ⟨G, ?_⟩
    intro T
    rw [data.eval_eq_incidenceUnionSign_readouts]
    have hhyperplaneNot :
        data.hyperplaneLabel (rowReadout data.leftNormal.1 T) ≠
          incidenceSelectedSign := by
      intro hw
      exact hhyperplane ⟨_, hw⟩
    rw [incidenceUnionSign_eq_right_of_left_ne_selected _ _ hhyperplaneNot]
    rfl

end CompatibleIncidenceUnion

/-- Every geometric generalized cross in positive dimensions is the literal
incidence indicator of a compatible family of outside points and hyperplanes. -/
theorem GeometricCross.exists_compatibleIncidenceUnion_eval_eq
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q) (G : GeometricCross p q) :
    ∃ data : CompatibleIncidenceUnion p q, ∀ T, data.eval T = G T := by
  let u₀ := firstCoordinateNonzeroVector p hp
  let v₀ := firstCoordinateNonzeroVector q hq
  cases G with
  | rowSketch u φ =>
      by_cases hu : u = 0
      · let data : CompatibleIncidenceUnion p q :=
          { leftNormal := u₀
            rightDirection := v₀
            hyperplaneLabel := fun _ ↦ φ 0
            pointLabel := fun _ ↦ incidenceUnselectedSign
            compatible := by
              intro w c hw hc
              exact (incidenceSelectedSign_ne_unselected hc.symm).elim }
        refine ⟨data, ?_⟩
        intro T
        rw [data.eval_eq_incidenceUnionSign_readouts]
        rw [incidenceUnionSign_eq_left_of_right_ne_selected]
        · simp [data, GeometricCross.eval, hu, rowReadout]
        · exact incidenceSelectedSign_ne_unselected.symm
      · let data : CompatibleIncidenceUnion p q :=
          { leftNormal := ⟨u, hu⟩
            rightDirection := v₀
            hyperplaneLabel := φ
            pointLabel := fun _ ↦ incidenceUnselectedSign
            compatible := by
              intro w c hw hc
              exact (incidenceSelectedSign_ne_unselected hc.symm).elim }
        refine ⟨data, ?_⟩
        intro T
        rw [data.eval_eq_incidenceUnionSign_readouts]
        rw [incidenceUnionSign_eq_left_of_right_ne_selected]
        · rfl
        · exact incidenceSelectedSign_ne_unselected.symm
  | columnSketch v ψ =>
      by_cases hv : v = 0
      · let data : CompatibleIncidenceUnion p q :=
          { leftNormal := u₀
            rightDirection := v₀
            hyperplaneLabel := fun _ ↦ incidenceUnselectedSign
            pointLabel := fun _ ↦ ψ 0
            compatible := by
              intro w c hw hc
              exact (incidenceSelectedSign_ne_unselected hw.symm).elim }
        refine ⟨data, ?_⟩
        intro T
        rw [data.eval_eq_incidenceUnionSign_readouts]
        rw [incidenceUnionSign_eq_right_of_left_ne_selected]
        · simp [data, GeometricCross.eval, hv, columnReadout]
        · exact incidenceSelectedSign_ne_unselected.symm
      · let data : CompatibleIncidenceUnion p q :=
          { leftNormal := u₀
            rightDirection := ⟨v, hv⟩
            hyperplaneLabel := fun _ ↦ incidenceUnselectedSign
            pointLabel := ψ
            compatible := by
              intro w c hw hc
              exact (incidenceSelectedSign_ne_unselected hw.symm).elim }
        refine ⟨data, ?_⟩
        intro T
        rw [data.eval_eq_incidenceUnionSign_readouts]
        rw [incidenceUnionSign_eq_right_of_left_ne_selected]
        · rfl
        · exact incidenceSelectedSign_ne_unselected.symm
  | mixedCross u v hu hv sigma φ ψ =>
      let data : CompatibleIncidenceUnion p q :=
        { leftNormal := ⟨u, hu⟩
          rightDirection := ⟨v, hv⟩
          hyperplaneLabel := extendDotFiberSign v sigma φ
          pointLabel := extendDotFiberSign u (sigma + 1) ψ
          compatible := by
            intro w c hw hc hincidence
            have hwFiber : dotProduct v w = sigma :=
              dotProduct_eq_of_extendDotFiberSign_eq_selected v sigma φ w hw
            have hcFiber : dotProduct u c = sigma + 1 :=
              dotProduct_eq_of_extendDotFiberSign_eq_selected u (sigma + 1) ψ c hc
            change dotProduct u c + dotProduct w v = 0 at hincidence
            rw [dotProduct_comm w v] at hincidence
            have heq := (f2_add_eq_zero_iff_eq _ _).1 hincidence
            rw [hcFiber, hwFiber] at heq
            exact ((f2_eq_add_one_iff_ne sigma sigma).1 heq.symm) rfl }
      refine ⟨data, ?_⟩
      intro T
      rw [data.eval_eq_incidenceUnionSign_readouts]
      by_cases hbranch : dotProduct v (rowReadout u T) = sigma
      · have hcolumn : dotProduct u (columnReadout T v) = sigma :=
          (dotProduct_rowReadout_eq_dotProduct_columnReadout u v T).symm.trans hbranch
        have hcolumnNe : dotProduct u (columnReadout T v) ≠ sigma + 1 := by
          rw [hcolumn]
          intro heq
          exact ((f2_eq_add_one_iff_ne sigma sigma).1 heq) rfl
        rw [incidenceUnionSign_eq_left_of_right_ne_selected]
        · simp [data, extendDotFiberSign, GeometricCross.eval, hbranch]
        · simp only [data, extendDotFiberSign, hcolumnNe]
          change incidenceUnselectedSign ≠ incidenceSelectedSign
          exact incidenceSelectedSign_ne_unselected.symm
      · have hrow : dotProduct v (rowReadout u T) = sigma + 1 :=
          (f2_eq_add_one_iff_ne _ _).2 hbranch
        have hcolumn : dotProduct u (columnReadout T v) = sigma + 1 :=
          (dotProduct_rowReadout_eq_dotProduct_columnReadout u v T).symm.trans hrow
        rw [incidenceUnionSign_eq_right_of_left_ne_selected]
        · simp [data, extendDotFiberSign, GeometricCross.eval, hbranch, hcolumn]
        · simp only [data, extendDotFiberSign, hbranch]
          change incidenceUnselectedSign ≠ incidenceSelectedSign
          exact incidenceSelectedSign_ne_unselected.symm

/-- A sign function is represented by a literal compatible union of point- and
hyperplane-incidence classes. -/
def IsCompatibleIncidenceUnion {p q : ℕ} (g : MatrixSpace p q → Sign) : Prop :=
  ∃ data : CompatibleIncidenceUnion p q, ∀ T, g T = data.eval T

/-- Equivalence of the geometric and affine-fiber presentations: for `p, q ≥ 1`, a sign function is
the indicator of a compatible incidence union of outside points and hyperplanes iff it is a
geometric generalized cross. -/
theorem isCompatibleIncidenceUnion_iff_isGeometricGeneralizedCross
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (g : MatrixSpace p q → Sign) :
    IsCompatibleIncidenceUnion g ↔ IsGeometricGeneralizedCross g := by
  constructor
  · rintro ⟨data, hdata⟩
    obtain ⟨G, hG⟩ := data.exists_geometricCross_eval_eq
    refine ⟨G, ?_⟩
    intro T
    exact (hdata T).trans (hG T)
  · rintro ⟨G, hG⟩
    obtain ⟨data, hdata⟩ := G.exists_compatibleIncidenceUnion_eval_eq p hp q hq
    refine ⟨data, ?_⟩
    intro T
    exact (hG T).trans (hdata T).symm

end
end Grassmann.BilinearForms
