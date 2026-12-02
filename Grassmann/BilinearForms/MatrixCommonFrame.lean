import Grassmann.BilinearForms.DegreeOne
import Grassmann.BilinearForms.MatrixCommonFrameAtoms

/-!
# Exact matrix common-frame theorem

For `p, q ≥ 1`, every pointwise-multiplicative subgroup `H` of sign functions on `F₂^{p×q}` whose
elements all have Boolean matrix degree one is measurable with respect to one common pure-row,
pure-column, or mixed generalized-cross partition (`matrixCommonFrame`).

The proof partitions the matrices into evaluation cells (matrices on which every element of `H`
takes prescribed values).  By character orthogonality each cell indicator has degree one, so the
exact classification writes it as a compatible incidence union of row and column atoms.  The
selected atoms of all cells are pairwise disjoint, and
`MatrixIncidenceAtom.exists_frame_of_pairwise_disjoint` places them in one common frame.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Multiplicative subgroups of matrix sign functions inherit the finite structure
of their ambient function space. -/
noncomputable instance matrixSignSubgroupFintype {p q : ℕ}
    (H : Subgroup (MatrixSpace p q → Sign)) : Fintype H :=
  Fintype.ofFinite H

/-- Equality of finite sign characters is decidable. -/
noncomputable instance matrixSignCharacterDecidableEq {p q : ℕ}
    (H : Subgroup (MatrixSpace p q → Sign)) : DecidableEq (H →* Sign) :=
  Classical.decEq _

namespace MatrixCrossFrame

/-- A sign function is measurable with respect to a common cross frame: for a row frame `u` it is a
function of `uᵀT`, for a column frame `v` a function of `T v`, and for a mixed frame `(u, v, σ)`
it is a function of `uᵀT` where `⟨v, uᵀT⟩ = σ` and a function of `T v` elsewhere. -/
def Measurable {p q : ℕ} :
    MatrixCrossFrame p q → (MatrixSpace p q → Sign) → Prop
  | .row u, f => ∃ phi : (Fin q → F2) → Sign,
      ∀ T, f T = phi (rowReadout u.1 T)
  | .column v, f => ∃ psi : (Fin p → F2) → Sign,
      ∀ T, f T = psi (columnReadout T v.1)
  | .mixed u v sigma, f =>
      ∃ phi : (Fin q → F2) → Sign, ∃ psi : (Fin p → F2) → Sign,
        ∀ T, f T = if dotProduct v.1 (rowReadout u.1 T) = sigma then
          phi (rowReadout u.1 T) else psi (columnReadout T v.1)

end MatrixCrossFrame

/-- Evaluation at a matrix, restricted to a multiplicative subgroup of signs. -/
def matrixSubgroupEvaluation {p q : ℕ}
    (H : Subgroup (MatrixSpace p q → Sign)) (T : MatrixSpace p q) : H →* Sign where
  toFun h := h.1 T
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The Boolean indicator of the evaluation cell of `lambda`: the matrices `T` at which evaluation
on the subgroup `H` is the character `lambda`. -/
def matrixEvaluationCell {p q : ℕ}
    (H : Subgroup (MatrixSpace p q → Sign)) (lambda : H →* Sign)
    (T : MatrixSpace p q) : Bool :=
  by
    classical
    exact decide (matrixSubgroupEvaluation H T = lambda)

/-- The real character comparing two sign-valued subgroup characters. -/
def matrixEvaluationComparisonCharacter {p q : ℕ}
    {H : Subgroup (MatrixSpace p q → Sign)} (lambda mu : H →* Sign) : H →* ℝ where
  toFun h := (lambda h : ℝ) * (mu h : ℝ)
  map_one' := by
    norm_num
  map_mul' a b := by
    simp only [map_mul, Sign.coe_mul]
    ring

/-- The comparison character is trivial exactly when its two sign characters agree. -/
theorem matrixEvaluationComparisonCharacter_eq_one_iff {p q : ℕ}
    {H : Subgroup (MatrixSpace p q → Sign)} (lambda mu : H →* Sign) :
    matrixEvaluationComparisonCharacter lambda mu = 1 ↔ lambda = mu := by
  constructor
  · intro hcharacter
    ext h
    have hreal : (lambda h : ℝ) * (mu h : ℝ) = 1 := by
      have := DFunLike.congr_fun hcharacter h
      exact this
    have hsign : lambda h * mu h = 1 := by
      apply Subtype.ext
      exact hreal
    have := (mul_eq_one_iff_eq_inv.mp hsign)
    change lambda h = mu h at this
    exact congrArg Subtype.val this
  · rintro rfl
    ext h
    have hself := congrArg Subtype.val (Sign.mul_self (lambda h))
    exact hself

/-- Character orthogonality for two evaluation characters of the subgroup. -/
theorem sum_matrixEvaluationComparisonCharacter {p q : ℕ}
    {H : Subgroup (MatrixSpace p q → Sign)} (lambda mu : H →* Sign) :
    ∑ h : H, matrixEvaluationComparisonCharacter lambda mu h =
      if lambda = mu then Fintype.card H else 0 := by
  classical
  rw [sum_hom_units]
  simp only [matrixEvaluationComparisonCharacter_eq_one_iff]

/-- Orthogonality writes a cell indicator as the average of the subgroup signs. -/
theorem card_mul_matrixEvaluationCellReal_eq_sum {p q : ℕ}
    (H : Subgroup (MatrixSpace p q → Sign)) (lambda : H →* Sign)
    (T : MatrixSpace p q) :
    (Fintype.card H : ℝ) * boolMatrixReal (matrixEvaluationCell H lambda) T =
      ∑ h : H, (lambda h : ℝ) * (h.1 T : ℝ) := by
  classical
  have hsum := sum_matrixEvaluationComparisonCharacter lambda
    (matrixSubgroupEvaluation H T)
  change (Fintype.card H : ℝ) *
      (if decide (matrixSubgroupEvaluation H T = lambda) then 1 else 0) = _
  rw [show (∑ h : H, (lambda h : ℝ) * (h.1 T : ℝ)) =
      ∑ h : H, matrixEvaluationComparisonCharacter lambda
        (matrixSubgroupEvaluation H T) h by rfl]
  rw [hsum]
  by_cases heq : matrixSubgroupEvaluation H T = lambda
  · subst lambda
    simp
  · have hne : lambda ≠ matrixSubgroupEvaluation H T := Ne.symm heq
    simp [heq, hne]

/-- Every evaluation-cell indicator has Boolean matrix degree at most one when every
subgroup element does. -/
theorem matrixEvaluationCell_degreeOne {p q : ℕ}
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1)
    (lambda : H →* Sign) :
    IsZeroOneMatrixDegreeOne (matrixEvaluationCell H lambda) := by
  intro A hA
  have hfun :
      (fun T : MatrixSpace p q =>
        (Fintype.card H : ℝ) * boolMatrixReal (matrixEvaluationCell H lambda) T) =
      fun T => ∑ h : H, (lambda h : ℝ) * (h.1 T : ℝ) := by
    funext T
    exact card_mul_matrixEvaluationCellReal_eq_sum H lambda T
  have hcoeff := congrArg (fun f : MatrixSpace p q → ℝ => matrixFourierCoeff f A) hfun
  rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_sum] at hcoeff
  have hzero :
      ∑ h : H, matrixFourierCoeff (fun T : MatrixSpace p q =>
        (lambda h : ℝ) * (h.1 T : ℝ)) A = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    rw [matrixFourierCoeff_const_mul, hdegree h A hA, mul_zero]
  rw [hzero] at hcoeff
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hcoeff).resolve_left hcard

/-- Incidence-union data for one evaluation cell, supplied by the exact
Boolean degree-one classification. -/
noncomputable def matrixEvaluationCellIncidenceData
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1)
    (lambda : H →* Sign) : CompatibleIncidenceUnion p q :=
  Classical.choose ((binaryBilinearFormsDegreeOne_iff_compatibleIncidenceUnion
    p hp q hq (matrixEvaluationCell H lambda)).1
      (matrixEvaluationCell_degreeOne H hdegree lambda))

/-- The chosen incidence union is exactly the indicated evaluation cell. -/
theorem matrixEvaluationCellIncidenceData_spec
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1)
    (lambda : H →* Sign) (T : MatrixSpace p q) :
    matrixEvaluationCell H lambda T = boolSignEquiv.symm
      (matrixEvaluationCellIncidenceData p hp q hq H hdegree lambda |>.eval T) := by
  exact Classical.choose_spec ((binaryBilinearFormsDegreeOne_iff_compatibleIncidenceUnion
    p hp q hq (matrixEvaluationCell H lambda)).1
      (matrixEvaluationCell_degreeOne H hdegree lambda)) T

namespace CompatibleIncidenceUnion

/-- An incidence union selects the row or column atom carrying one of its selected labels. -/
def SelectsAtom {p q : ℕ} (data : CompatibleIncidenceUnion p q) :
    MatrixIncidenceAtom p q → Prop
  | .row u w => u = data.leftNormal ∧ data.hyperplaneLabel w = incidenceSelectedSign
  | .column v c => v = data.rightDirection ∧ data.pointLabel c = incidenceSelectedSign

/-- Distinct atoms selected by one compatible incidence union are disjoint. -/
theorem disjoint_carrier_of_selectsAtom {p q : ℕ}
    (data : CompatibleIncidenceUnion p q) {a b : MatrixIncidenceAtom p q}
    (ha : data.SelectsAtom a) (hb : data.SelectsAtom b) (hne : a ≠ b) :
    Disjoint a.carrier b.carrier := by
  cases a with
  | row u w =>
      cases b with
      | row u' w' =>
          rcases ha with ⟨rfl, hw⟩
          rcases hb with ⟨rfl, hw'⟩
          apply (MatrixIncidenceAtom.row_disjoint_iff _ _ _ _).2
          refine ⟨rfl, ?_⟩
          intro hww'
          apply hne
          subst w'
          rfl
      | column v c =>
          rcases ha with ⟨rfl, hw⟩
          rcases hb with ⟨rfl, hc⟩
          apply (MatrixIncidenceAtom.row_column_disjoint_iff _ _ _ _).2
          intro hshared
          have hbit := data.compatibility_bit_eq_one w c hw hc
          rw [hshared, f2_add_self] at hbit
          norm_num at hbit
  | column v c =>
      cases b with
      | row u w =>
          apply Disjoint.symm
          rcases ha with ⟨rfl, hc⟩
          rcases hb with ⟨rfl, hw⟩
          apply (MatrixIncidenceAtom.row_column_disjoint_iff _ _ _ _).2
          intro hshared
          have hbit := data.compatibility_bit_eq_one w c hw hc
          rw [hshared, f2_add_self] at hbit
          norm_num at hbit
      | column v' c' =>
          rcases ha with ⟨rfl, hc⟩
          rcases hb with ⟨rfl, hc'⟩
          apply (MatrixIncidenceAtom.column_disjoint_iff _ _ _ _).2
          refine ⟨rfl, ?_⟩
          intro hcc'
          apply hne
          subst c'
          rfl

/-- Membership in a selected atom forces membership in the represented evaluation cell. -/
theorem evaluation_eq_of_selectsAtom
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1)
    (lambda : H →* Sign) {a : MatrixIncidenceAtom p q}
    (ha : (matrixEvaluationCellIncidenceData p hp q hq H hdegree lambda).SelectsAtom a)
    {T : MatrixSpace p q} (hT : T ∈ a.carrier) :
    matrixSubgroupEvaluation H T = lambda := by
  let data := matrixEvaluationCellIncidenceData p hp q hq H hdegree lambda
  have hmember : data.incidenceMember T := by
    cases a with
    | row u w =>
        rcases ha with ⟨hu, hw⟩
        subst u
        apply Or.inl
        exact (data.exists_selected_hyperplane_iff T).2 (by
          rw [hT]
          exact hw)
    | column v c =>
        rcases ha with ⟨hv, hc⟩
        subst v
        apply Or.inr
        exact (data.exists_selected_point_iff T).2 (by
          rw [hT]
          exact hc)
  have hdataSelected : data.eval T = incidenceSelectedSign := by
    simp [CompatibleIncidenceUnion.eval, hmember]
  have hcell := matrixEvaluationCellIncidenceData_spec p hp q hq H hdegree lambda T
  change matrixEvaluationCell H lambda T = boolSignEquiv.symm (data.eval T) at hcell
  rw [hdataSelected] at hcell
  have hcellTrue : matrixEvaluationCell H lambda T = true := by
    norm_num [boolSignEquiv, incidenceSelectedSign] at hcell ⊢
    exact hcell
  by_contra hne
  have hcellFalse : matrixEvaluationCell H lambda T = false := by
    simp [matrixEvaluationCell, hne]
  rw [hcellFalse] at hcellTrue
  contradiction

end CompatibleIncidenceUnion

/-- The union of all incidence atoms selected by all subgroup evaluation cells. -/
def matrixEvaluationAtoms
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1) :
    Set (MatrixIncidenceAtom p q) :=
  {a | ∃ lambda : H →* Sign,
    (matrixEvaluationCellIncidenceData p hp q hq H hdegree lambda).SelectsAtom a}

/-- The atoms selected by all evaluation cells are pairwise disjoint. -/
theorem matrixEvaluationAtoms_pairwiseDisjoint
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1) :
    (matrixEvaluationAtoms p hp q hq H hdegree).Pairwise
      fun a b => Disjoint a.carrier b.carrier := by
  intro a ha b hb hab
  obtain ⟨lambda, halambda⟩ := ha
  obtain ⟨mu, hbmu⟩ := hb
  by_cases hlambda : lambda = mu
  · subst mu
    exact CompatibleIncidenceUnion.disjoint_carrier_of_selectsAtom
      _ halambda hbmu hab
  · refine Set.disjoint_left.2 ?_
    intro T hTa hTb
    have hTlambda := CompatibleIncidenceUnion.evaluation_eq_of_selectsAtom
      p hp q hq H hdegree lambda halambda hTa
    have hTmu := CompatibleIncidenceUnion.evaluation_eq_of_selectsAtom
      p hp q hq H hdegree mu hbmu hTb
    exact hlambda (hTlambda.symm.trans hTmu)

/-- Every matrix belongs to an atom selected by its own evaluation cell. -/
theorem exists_matrixEvaluationAtom_mem
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1)
    (T : MatrixSpace p q) :
    ∃ a ∈ matrixEvaluationAtoms p hp q hq H hdegree, T ∈ a.carrier := by
  let lambda := matrixSubgroupEvaluation H T
  let data := matrixEvaluationCellIncidenceData p hp q hq H hdegree lambda
  have hcellTrue : matrixEvaluationCell H lambda T = true := by
    simp [matrixEvaluationCell, lambda]
  have hspec := matrixEvaluationCellIncidenceData_spec p hp q hq H hdegree lambda T
  change matrixEvaluationCell H lambda T = boolSignEquiv.symm (data.eval T) at hspec
  rw [hcellTrue] at hspec
  have hdataSelected : data.eval T = incidenceSelectedSign := by
    apply boolSignEquiv.symm.injective
    norm_num [boolSignEquiv, incidenceSelectedSign] at hspec ⊢
    exact hspec
  have hmember : data.incidenceMember T := by
    by_contra hnot
    have hunselected : data.eval T = incidenceUnselectedSign := by
      simp [CompatibleIncidenceUnion.eval, hnot]
    rw [hunselected] at hdataSelected
    exact incidenceSelectedSign_ne_unselected hdataSelected.symm
  rcases hmember with hhyperplane | hpoint
  · obtain ⟨w, hw, hcontainment⟩ := hhyperplane
    let a : MatrixIncidenceAtom p q := .row data.leftNormal w
    refine ⟨a, ?_, ?_⟩
    · exact ⟨lambda, rfl, hw⟩
    · change rowReadout data.leftNormal.1 T = w
      exact (BilinearAmbientHyperplane.bilinearMatrixGraph_le_subspace_iff
        (data.hyperplane w) T).1 hcontainment
  · obtain ⟨c, hc, hincidence⟩ := hpoint
    let a : MatrixIncidenceAtom p q := .column data.rightDirection c
    refine ⟨a, ?_, ?_⟩
    · exact ⟨lambda, rfl, hc⟩
    · change columnReadout T data.rightDirection.1 = c
      exact (BilinearOutsidePoint.ambient_mem_bilinearMatrixGraph_iff
        (data.point c) T).1 hincidence

/-- Two matrices in one selected evaluation atom have the same value under every
subgroup function. -/
theorem subgroup_apply_eq_of_mem_matrixEvaluationAtom
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1)
    (h : H) {a : MatrixIncidenceAtom p q}
    (ha : a ∈ matrixEvaluationAtoms p hp q hq H hdegree)
    {T S : MatrixSpace p q} (hT : T ∈ a.carrier) (hS : S ∈ a.carrier) :
    h.1 T = h.1 S := by
  obtain ⟨lambda, halambda⟩ := ha
  have hTlambda := CompatibleIncidenceUnion.evaluation_eq_of_selectsAtom
    p hp q hq H hdegree lambda halambda hT
  have hSlambda := CompatibleIncidenceUnion.evaluation_eq_of_selectsAtom
    p hp q hq H hdegree lambda halambda hS
  exact congrArg (fun mu : H →* Sign => mu h) (hTlambda.trans hSlambda.symm)

/-- A chosen representative of every nonzero row-readout fiber. -/
noncomputable def rowAtomRepresentative {p q : ℕ} (u : NonzeroVector p)
    (w : Fin q → F2) : MatrixSpace p q :=
  Classical.choose (rowReadoutLinear_surjective u.2 w)

@[simp] theorem rowReadout_rowAtomRepresentative {p q : ℕ}
    (u : NonzeroVector p) (w : Fin q → F2) :
    rowReadout u.1 (rowAtomRepresentative u w) = w := by
  exact Classical.choose_spec (rowReadoutLinear_surjective u.2 w)

/-- A chosen representative of every nonzero column-readout fiber. -/
noncomputable def columnAtomRepresentative {p q : ℕ} (v : NonzeroVector q)
    (c : Fin p → F2) : MatrixSpace p q :=
  (rowAtomRepresentative v c).transpose

@[simp] theorem columnReadout_columnAtomRepresentative {p q : ℕ}
    (v : NonzeroVector q) (c : Fin p → F2) :
    columnReadout (columnAtomRepresentative v c) v.1 = c := by
  rw [columnAtomRepresentative, columnReadout_transpose]
  exact rowReadout_rowAtomRepresentative v c

/-- Exact matrix common-frame theorem: for `p, q ≥ 1`, every pointwise-multiplicative subgroup of
Boolean matrix-degree-one signs is measurable with respect to one common pure-row, pure-column, or
mixed generalized-cross partition. -/
theorem matrixCommonFrame
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (MatrixSpace p q → Sign))
    (hdegree : ∀ h : H, IsBooleanMatrixDegreeOne h.1) :
    ∃ frame : MatrixCrossFrame p q, ∀ h : H, frame.Measurable h.1 := by
  let atoms := matrixEvaluationAtoms p hp q hq H hdegree
  have hcover : ∀ T : MatrixSpace p q, ∃ a ∈ atoms, T ∈ a.carrier := by
    intro T
    exact exists_matrixEvaluationAtom_mem p hp q hq H hdegree T
  have hnonempty : atoms.Nonempty := by
    obtain ⟨a, ha, _⟩ := hcover 0
    exact ⟨a, ha⟩
  obtain ⟨frame, hframe⟩ := MatrixIncidenceAtom.exists_frame_of_pairwise_disjoint
    atoms hnonempty (matrixEvaluationAtoms_pairwiseDisjoint p hp q hq H hdegree)
  refine ⟨frame, ?_⟩
  intro h
  cases frame with
  | row u =>
      refine ⟨fun w => h.1 (rowAtomRepresentative u w), ?_⟩
      intro T
      obtain ⟨a, ha, hTa⟩ := hcover T
      have hbelongs := hframe a ha
      cases a with
      | row u' w =>
          change u' = u at hbelongs
          subst u'
          have hrepresentative : rowAtomRepresentative u (rowReadout u.1 T) ∈
              MatrixIncidenceAtom.carrier (.row u w) := by
            change rowReadout u.1 (rowAtomRepresentative u (rowReadout u.1 T)) = w
            rw [rowReadout_rowAtomRepresentative]
            exact hTa
          exact subgroup_apply_eq_of_mem_matrixEvaluationAtom
            p hp q hq H hdegree h ha hTa hrepresentative
      | column v c => exact hbelongs.elim
  | column v =>
      refine ⟨fun c => h.1 (columnAtomRepresentative v c), ?_⟩
      intro T
      obtain ⟨a, ha, hTa⟩ := hcover T
      have hbelongs := hframe a ha
      cases a with
      | row u w => exact hbelongs.elim
      | column v' c =>
          change v' = v at hbelongs
          subst v'
          have hrepresentative : columnAtomRepresentative v (columnReadout T v.1) ∈
              MatrixIncidenceAtom.carrier (.column v c) := by
            change columnReadout (columnAtomRepresentative v (columnReadout T v.1)) v.1 = c
            rw [columnReadout_columnAtomRepresentative]
            exact hTa
          exact subgroup_apply_eq_of_mem_matrixEvaluationAtom
            p hp q hq H hdegree h ha hTa hrepresentative
  | mixed u v sigma =>
      refine ⟨fun w => h.1 (rowAtomRepresentative u w),
        fun c => h.1 (columnAtomRepresentative v c), ?_⟩
      intro T
      by_cases hbranch : dotProduct v.1 (rowReadout u.1 T) = sigma
      · rw [ite_eq_left hbranch]
        obtain ⟨a, ha, hTa⟩ := hcover T
        have hbelongs := hframe a ha
        cases a with
        | row u' w =>
            rcases hbelongs with ⟨hu', _⟩
            subst u'
            have hrepresentative : rowAtomRepresentative u (rowReadout u.1 T) ∈
                MatrixIncidenceAtom.carrier (.row u w) := by
              change rowReadout u.1 (rowAtomRepresentative u (rowReadout u.1 T)) = w
              rw [rowReadout_rowAtomRepresentative]
              exact hTa
            exact subgroup_apply_eq_of_mem_matrixEvaluationAtom
              p hp q hq H hdegree h ha hTa hrepresentative
        | column v' c =>
            rcases hbelongs with ⟨hv', hc⟩
            subst v'
            have hshared : dotProduct u.1 c = sigma := by
              rw [← hTa, ← dotProduct_rowReadout_eq_dotProduct_columnReadout]
              exact hbranch
            have : sigma = sigma + 1 := hshared.symm.trans hc
            exact ((f2_eq_add_one_iff_ne sigma sigma).1 this rfl).elim
      · rw [ite_eq_right hbranch]
        obtain ⟨a, ha, hTa⟩ := hcover T
        have hbelongs := hframe a ha
        cases a with
        | row u' w =>
            rcases hbelongs with ⟨hu', hw⟩
            subst u'
            apply (hbranch ?_).elim
            rw [hTa]
            exact hw
        | column v' c =>
            rcases hbelongs with ⟨hv', _⟩
            subst v'
            have hrepresentative :
                columnAtomRepresentative v (columnReadout T v.1) ∈
                  MatrixIncidenceAtom.carrier (.column v c) := by
              change columnReadout
                (columnAtomRepresentative v (columnReadout T v.1)) v.1 = c
              rw [columnReadout_columnAtomRepresentative]
              exact hTa
            exact subgroup_apply_eq_of_mem_matrixEvaluationAtom
              p hp q hq H hdegree h ha hTa hrepresentative

end
end Grassmann.BilinearForms
