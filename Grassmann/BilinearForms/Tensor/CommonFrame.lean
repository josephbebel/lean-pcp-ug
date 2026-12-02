import Grassmann.BilinearForms.Tensor.ScalarClassification

/-!
# The exact tensor common-frame theorem

On three-tensors `T ∈ F₂^{p×r×q}`, a sign function has pure-tensor degree one when its nonzero
Fourier coefficients sit on pure tensors `a ⊗ b ⊗ c`. This file proves `tensorCommonFrame`: every
multiplicative subgroup `H` of such sign functions is measurable in one common Segre frame
(`TensorCrossFrame`). The proof partitions the tensors into evaluation cells, the fibers of
`T ↦ (h T)_{h ∈ H}`. Each cell indicator again has pure-tensor Fourier support, so by the
Segre-frame refinement of `Grassmann.BilinearForms.Tensor.ScalarClassification` it is measurable in
some Segre frame and hence a union of contraction atoms of that frame. The atoms selected in this
way are pairwise disjoint, and the atom rigidity of
`Grassmann.BilinearForms.Tensor.CommonFrameAtoms` places them all in one common frame.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The sign function `T ↦ boolSignEquiv (f T)` of a Boolean function `f` on tensors
(`true ↦ -1`, `false ↦ 1`). -/
def boolTensorSign {p r q : ℕ} (f : TensorSpace p r q → Bool) :
    TensorSpace p r q → Sign :=
  fun T => boolSignEquiv (f T)

/-- At every nonzero tensor frequency, the Fourier coefficient of the sign lift is `-2` times that
of the `{0, 1}` indicator of `f`. -/
theorem tensorFourierCoeff_boolTensorSign_eq_neg_two_mul
    {p r q : ℕ} (f : TensorSpace p r q → Bool) (A : TensorSpace p r q)
    (hA : A ≠ 0) :
    tensorFourierCoeff (fun T => (boolTensorSign f T : ℝ)) A =
      -2 * tensorFourierCoeff (fun T => if f T then 1 else 0) A := by
  have hflat : tensorFlattenUV p r q A ≠ 0 := by
    intro hzero
    apply hA
    apply (tensorFlattenUV p r q).injective
    rw [hzero]
    rfl
  change matrixFourierCoeff
      (fun M : MatrixSpace (p * r) q =>
        (boolSignEquiv (f ((tensorFlattenUV p r q).symm M)) : ℝ))
        (tensorFlattenUV p r q A) =
    -2 * matrixFourierCoeff
      (fun M : MatrixSpace (p * r) q =>
        if f ((tensorFlattenUV p r q).symm M) then 1 else 0)
        (tensorFlattenUV p r q A)
  exact matrixFourierCoeff_boolMatrixSign_eq_neg_two_mul
    (fun M : MatrixSpace (p * r) q =>
      f ((tensorFlattenUV p r q).symm M)) (tensorFlattenUV p r q A) hflat

/-- A Boolean function on tensors has pure-tensor degree one (as a `{0, 1}`-valued function) if
and only if its sign lift does. -/
theorem isZeroOneTensorDegreeOne_iff_boolTensorSign
    {p r q : ℕ} (f : TensorSpace p r q → Bool) :
    IsZeroOneTensorDegreeOne f ↔ IsBooleanTensorDegreeOne (boolTensorSign f) := by
  constructor
  · intro hf A hnot
    have hA : A ≠ 0 := by
      intro hzero
      apply hnot
      exact Or.inl hzero
    rw [tensorFourierCoeff_boolTensorSign_eq_neg_two_mul f A hA, hf A hnot]
    ring
  · intro hf A hnot
    have hA : A ≠ 0 := by
      intro hzero
      apply hnot
      exact Or.inl hzero
    have hsign := hf A hnot
    rw [tensorFourierCoeff_boolTensorSign_eq_neg_two_mul f A hA] at hsign
    nlinarith

@[simp] theorem tensorSelectedSet_boolTensorSign
    {p r q : ℕ} (f : TensorSpace p r q → Bool) :
    tensorSelectedSet (boolTensorSign f) = f := by
  funext T
  exact boolSignEquiv.symm_apply_apply (f T)

namespace TensorCrossFrame

/-- The contraction atom of `frame` containing `T`: for the mode that `frame` selects on the shared
scalar of `T`, the fiber of the corresponding two-factor readout through `T`. -/
def atomAt {p r q : ℕ} (frame : TensorCrossFrame p r q)
    (T : TensorSpace p r q) : TensorIncidenceAtom p r q :=
  match frame.mode (frame.sharedBit T) with
  | .uv => .uv frame.a frame.b (tensorUVReadout frame.a.1 frame.b.1 T)
  | .uw => .uw frame.a frame.c (tensorUWReadout frame.a.1 frame.c.1 T)
  | .vw => .vw frame.b frame.c (tensorVWReadout frame.b.1 frame.c.1 T)

/-- Every tensor lies in its atom `frame.atomAt T`. -/
theorem mem_carrier_atomAt {p r q : ℕ} (frame : TensorCrossFrame p r q)
    (T : TensorSpace p r q) : T ∈ (frame.atomAt T).carrier := by
  cases hmode : frame.mode (frame.sharedBit T) <;>
    simp [atomAt, hmode, TensorIncidenceAtom.carrier]

/-- The atom `frame.atomAt T` belongs to `frame`. -/
theorem atomAt_belongsToFrame {p r q : ℕ} (frame : TensorCrossFrame p r q)
    (T : TensorSpace p r q) : (frame.atomAt T).BelongsToFrame frame := by
  cases hmode : frame.mode (frame.sharedBit T)
  · simp only [atomAt, hmode]
    exact ⟨rfl, rfl, by
      simpa [TensorCrossFrame.sharedBit] using hmode⟩
  · simp only [atomAt, hmode]
    refine ⟨rfl, rfl, ?_⟩
    rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout]
    simpa [TensorCrossFrame.sharedBit] using hmode
  · simp only [atomAt, hmode]
    refine ⟨rfl, rfl, ?_⟩
    rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout]
    simpa [TensorCrossFrame.sharedBit] using hmode

/-- Two atoms of one Segre frame that meet are the same atom. -/
theorem atom_eq_of_belongsToFrame_of_mem
    {p r q : ℕ} (frame : TensorCrossFrame p r q)
    {atom atom' : TensorIncidenceAtom p r q}
    (hatom : atom.BelongsToFrame frame)
    (hatom' : atom'.BelongsToFrame frame) {T : TensorSpace p r q}
    (hT : T ∈ atom.carrier) (hT' : T ∈ atom'.carrier) : atom = atom' := by
  cases atom with
  | uv a b z =>
      rcases hatom with ⟨rfl, rfl, hzmode⟩
      cases atom' with
      | uv a' b' z' =>
          rcases hatom' with ⟨rfl, rfl, hz'mode⟩
          congr
          exact hT.symm.trans hT'
      | uw a' c' y =>
          rcases hatom' with ⟨rfl, rfl, hymode⟩
          have hscalar : dotProduct frame.c.1 z = dotProduct frame.b.1 y := by
            rw [← hT, ← hT']
            exact dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout
              frame.a.1 frame.b.1 frame.c.1 T
          rw [hscalar] at hzmode
          rw [hzmode] at hymode
          contradiction
      | vw b' c' x =>
          rcases hatom' with ⟨rfl, rfl, hxmode⟩
          have hscalar : dotProduct frame.c.1 z = dotProduct frame.a.1 x := by
            rw [← hT, ← hT']
            exact dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout
              frame.a.1 frame.b.1 frame.c.1 T
          rw [hscalar] at hzmode
          rw [hzmode] at hxmode
          contradiction
  | uw a c y =>
      rcases hatom with ⟨rfl, rfl, hymode⟩
      cases atom' with
      | uv a' b' z =>
          rcases hatom' with ⟨rfl, rfl, hzmode⟩
          have hscalar : dotProduct frame.b.1 y = dotProduct frame.c.1 z := by
            rw [← hT, ← hT']
            exact (dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout
              frame.a.1 frame.b.1 frame.c.1 T).symm
          rw [hscalar] at hymode
          rw [hymode] at hzmode
          contradiction
      | uw a' c' y' =>
          rcases hatom' with ⟨rfl, rfl, hy'mode⟩
          congr
          exact hT.symm.trans hT'
      | vw b' c' x =>
          rcases hatom' with ⟨rfl, rfl, hxmode⟩
          have hscalar : dotProduct frame.b.1 y = dotProduct frame.a.1 x := by
            rw [← hT, ← hT']
            exact dotProduct_tensorUWReadout_eq_dotProduct_tensorVWReadout
              frame.a.1 frame.b.1 frame.c.1 T
          rw [hscalar] at hymode
          rw [hymode] at hxmode
          contradiction
  | vw b c x =>
      rcases hatom with ⟨rfl, rfl, hxmode⟩
      cases atom' with
      | uv a' b' z =>
          rcases hatom' with ⟨rfl, rfl, hzmode⟩
          have hscalar : dotProduct frame.a.1 x = dotProduct frame.c.1 z := by
            rw [← hT, ← hT']
            exact (dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout
              frame.a.1 frame.b.1 frame.c.1 T).symm
          rw [hscalar] at hxmode
          rw [hxmode] at hzmode
          contradiction
      | uw a' c' y =>
          rcases hatom' with ⟨rfl, rfl, hymode⟩
          have hscalar : dotProduct frame.a.1 x = dotProduct frame.b.1 y := by
            rw [← hT, ← hT']
            exact (dotProduct_tensorUWReadout_eq_dotProduct_tensorVWReadout
              frame.a.1 frame.b.1 frame.c.1 T).symm
          rw [hscalar] at hxmode
          rw [hxmode] at hymode
          contradiction
      | vw b' c' x' =>
          rcases hatom' with ⟨rfl, rfl, hx'mode⟩
          congr
          exact hT.symm.trans hT'

/-- Distinct atoms belonging to one Segre frame have disjoint carriers. -/
theorem disjoint_carrier_of_belongsToFrame
    {p r q : ℕ} (frame : TensorCrossFrame p r q)
    {atom atom' : TensorIncidenceAtom p r q}
    (hatom : atom.BelongsToFrame frame)
    (hatom' : atom'.BelongsToFrame frame) (hne : atom ≠ atom') :
    Disjoint atom.carrier atom'.carrier := by
  refine Set.disjoint_left.2 ?_
  intro T hT hT'
  exact hne (frame.atom_eq_of_belongsToFrame_of_mem hatom hatom' hT hT')

/-- Frame measurability is exactly constancy on every contraction atom that
belongs to that frame. -/
theorem measurable_iff_constant_on_atoms
    {p r q : ℕ} {alpha : Type*} (frame : TensorCrossFrame p r q)
    (f : TensorSpace p r q → alpha) :
    frame.Measurable f ↔
      ∀ atom : TensorIncidenceAtom p r q, atom.BelongsToFrame frame →
        ∀ S ∈ atom.carrier, ∀ T ∈ atom.carrier, f S = f T := by
  constructor
  · rintro ⟨uvLabel, uwLabel, vwLabel, hf⟩ atom hatom S hS T hT
    cases atom with
    | uv a b z =>
        rcases hatom with ⟨rfl, rfl, hmode⟩
        change tensorUVReadout frame.a.1 frame.b.1 S = z at hS
        change tensorUVReadout frame.a.1 frame.b.1 T = z at hT
        have hsharedS : frame.sharedBit S = dotProduct frame.c.1 z := by
          rw [TensorCrossFrame.sharedBit, hS]
        have hsharedT : frame.sharedBit T = dotProduct frame.c.1 z := by
          rw [TensorCrossFrame.sharedBit, hT]
        rw [hf S, hf T, hsharedS, hsharedT, hmode, hS, hT]
    | uw a c y =>
        rcases hatom with ⟨rfl, rfl, hmode⟩
        change tensorUWReadout frame.a.1 frame.c.1 S = y at hS
        change tensorUWReadout frame.a.1 frame.c.1 T = y at hT
        have hsharedS : frame.sharedBit S = dotProduct frame.b.1 y := by
          rw [TensorCrossFrame.sharedBit,
            dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout, hS]
        have hsharedT : frame.sharedBit T = dotProduct frame.b.1 y := by
          rw [TensorCrossFrame.sharedBit,
            dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout, hT]
        rw [hf S, hf T, hsharedS, hsharedT, hmode, hS, hT]
    | vw b c x =>
        rcases hatom with ⟨rfl, rfl, hmode⟩
        change tensorVWReadout frame.b.1 frame.c.1 S = x at hS
        change tensorVWReadout frame.b.1 frame.c.1 T = x at hT
        have hsharedS : frame.sharedBit S = dotProduct frame.a.1 x := by
          rw [TensorCrossFrame.sharedBit,
            dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout, hS]
        have hsharedT : frame.sharedBit T = dotProduct frame.a.1 x := by
          rw [TensorCrossFrame.sharedBit,
            dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout, hT]
        rw [hf S, hf T, hsharedS, hsharedT, hmode, hS, hT]
  · intro hconstant
    let uvRep : (Fin q → F2) → TensorSpace p r q := fun z =>
      Classical.choose (TensorIncidenceAtom.tensorUVReadout_surjective
        frame.a frame.b z)
    let uwRep : (Fin r → F2) → TensorSpace p r q := fun y =>
      Classical.choose (TensorIncidenceAtom.tensorUWReadout_surjective
        frame.a frame.c y)
    let vwRep : (Fin p → F2) → TensorSpace p r q := fun x =>
      Classical.choose (TensorIncidenceAtom.tensorVWReadout_surjective
        frame.b frame.c x)
    refine ⟨fun z => f (uvRep z), fun y => f (uwRep y),
      fun x => f (vwRep x), ?_⟩
    intro T
    cases hmode : frame.mode (frame.sharedBit T)
    · have hbelongs :
          (TensorIncidenceAtom.uv frame.a frame.b
            (tensorUVReadout frame.a.1 frame.b.1 T)).BelongsToFrame frame :=
        ⟨rfl, rfl, by simpa [TensorCrossFrame.sharedBit] using hmode⟩
      apply hconstant _ hbelongs
      · change tensorUVReadout frame.a.1 frame.b.1 T =
          tensorUVReadout frame.a.1 frame.b.1 T
        rfl
      · exact Classical.choose_spec
          (TensorIncidenceAtom.tensorUVReadout_surjective frame.a frame.b
            (tensorUVReadout frame.a.1 frame.b.1 T))
    · have hbelongs :
          (TensorIncidenceAtom.uw frame.a frame.c
            (tensorUWReadout frame.a.1 frame.c.1 T)).BelongsToFrame frame := by
        refine ⟨rfl, rfl, ?_⟩
        rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout]
        exact hmode
      apply hconstant _ hbelongs
      · change tensorUWReadout frame.a.1 frame.c.1 T =
          tensorUWReadout frame.a.1 frame.c.1 T
        rfl
      · exact Classical.choose_spec
          (TensorIncidenceAtom.tensorUWReadout_surjective frame.a frame.c
            (tensorUWReadout frame.a.1 frame.c.1 T))
    · have hbelongs :
          (TensorIncidenceAtom.vw frame.b frame.c
            (tensorVWReadout frame.b.1 frame.c.1 T)).BelongsToFrame frame := by
        refine ⟨rfl, rfl, ?_⟩
        rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout]
        exact hmode
      apply hconstant _ hbelongs
      · change tensorVWReadout frame.b.1 frame.c.1 T =
          tensorVWReadout frame.b.1 frame.c.1 T
        rfl
      · exact Classical.choose_spec
          (TensorIncidenceAtom.tensorVWReadout_surjective frame.b frame.c
            (tensorVWReadout frame.b.1 frame.c.1 T))

end TensorCrossFrame

/-- Every evaluation cell of a subgroup of pure-tensor-degree-one sign functions is measurable in
some Segre frame. -/
theorem exists_frame_measurable_tensorEvaluationCell
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1)
    (lambda : H →* Sign) :
    ∃ frame : TensorCrossFrame p r q,
      frame.Measurable (tensorEvaluationCell H lambda) := by
  have hcellDegree := tensorEvaluationCell_degreeOne H hdegree lambda
  have hsignDegree : IsBooleanTensorDegreeOne
      (boolTensorSign (tensorEvaluationCell H lambda)) :=
    (isZeroOneTensorDegreeOne_iff_boolTensorSign
      (tensorEvaluationCell H lambda)).1 hcellDegree
  simpa only [tensorSelectedSet_boolTensorSign] using
    tensorSelectedSet_measurable p hp r hr q hq hsignDegree

/-- A Segre frame in which the evaluation cell of `λ` is measurable, chosen by
`exists_frame_measurable_tensorEvaluationCell`. -/
noncomputable def tensorEvaluationCellFrame
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1)
    (lambda : H →* Sign) : TensorCrossFrame p r q :=
  Classical.choose (exists_frame_measurable_tensorEvaluationCell
    p hp r hr q hq H hdegree lambda)

/-- The evaluation cell of `λ` is measurable in `tensorEvaluationCellFrame`. -/
theorem tensorEvaluationCellFrame_measurable
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1)
    (lambda : H →* Sign) :
    (tensorEvaluationCellFrame p hp r hr q hq H hdegree lambda).Measurable
      (tensorEvaluationCell H lambda) :=
  Classical.choose_spec (exists_frame_measurable_tensorEvaluationCell
    p hp r hr q hq H hdegree lambda)

/-- The atoms selected by the evaluation cells: for each character `λ` of `H` and each tensor `T`
in the cell of `λ`, the atom of the chosen frame `tensorEvaluationCellFrame` containing `T`. -/
def tensorEvaluationAtoms
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1) :
    Set (TensorIncidenceAtom p r q) :=
  {atom | ∃ lambda : H →* Sign, ∃ T : TensorSpace p r q,
    tensorEvaluationCell H lambda T = true ∧
      atom = (tensorEvaluationCellFrame
        p hp r hr q hq H hdegree lambda).atomAt T}

/-- The family of selected evaluation-cell atoms is nonempty. -/
theorem tensorEvaluationAtoms_nonempty
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1) :
    (tensorEvaluationAtoms p hp r hr q hq H hdegree).Nonempty := by
  let T : TensorSpace p r q := 0
  let lambda := tensorSubgroupEvaluation H T
  let frame := tensorEvaluationCellFrame p hp r hr q hq H hdegree lambda
  refine ⟨frame.atomAt T, lambda, T, ?_, rfl⟩
  simp [tensorEvaluationCell, lambda]

/-- Selected atoms from distinct evaluation cells, and distinct atoms from one
cell, are pairwise disjoint. -/
theorem tensorEvaluationAtoms_pairwise_disjoint
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1) :
    (tensorEvaluationAtoms p hp r hr q hq H hdegree).Pairwise
      fun atom atom' => Disjoint atom.carrier atom'.carrier := by
  rintro atom ⟨lambda, T, hcellT, rfl⟩
    atom' ⟨mu, U, hcellU, rfl⟩ hne
  let lambdaFrame := tensorEvaluationCellFrame
    p hp r hr q hq H hdegree lambda
  let muFrame := tensorEvaluationCellFrame
    p hp r hr q hq H hdegree mu
  refine Set.disjoint_left.2 ?_
  intro S hSlambda hSmu
  have hlambdaConstant :=
    (lambdaFrame.measurable_iff_constant_on_atoms
      (tensorEvaluationCell H lambda)).1
      (tensorEvaluationCellFrame_measurable
        p hp r hr q hq H hdegree lambda)
  have hmuConstant :=
    (muFrame.measurable_iff_constant_on_atoms
      (tensorEvaluationCell H mu)).1
      (tensorEvaluationCellFrame_measurable
        p hp r hr q hq H hdegree mu)
  have hcellS_lambda : tensorEvaluationCell H lambda S = true := by
    calc
      tensorEvaluationCell H lambda S = tensorEvaluationCell H lambda T :=
        hlambdaConstant _ (lambdaFrame.atomAt_belongsToFrame T)
          S hSlambda T (lambdaFrame.mem_carrier_atomAt T)
      _ = true := hcellT
  have hcellS_mu : tensorEvaluationCell H mu S = true := by
    calc
      tensorEvaluationCell H mu S = tensorEvaluationCell H mu U :=
        hmuConstant _ (muFrame.atomAt_belongsToFrame U)
          S hSmu U (muFrame.mem_carrier_atomAt U)
      _ = true := hcellU
  have hlambda : tensorSubgroupEvaluation H S = lambda := by
    change decide (tensorSubgroupEvaluation H S = lambda) = true at hcellS_lambda
    exact of_decide_eq_true hcellS_lambda
  have hmu : tensorSubgroupEvaluation H S = mu := by
    change decide (tensorSubgroupEvaluation H S = mu) = true at hcellS_mu
    exact of_decide_eq_true hcellS_mu
  have hlambdaMu : lambda = mu := hlambda.symm.trans hmu
  cases hlambdaMu
  apply hne
  exact lambdaFrame.atom_eq_of_belongsToFrame_of_mem
    (lambdaFrame.atomAt_belongsToFrame T)
    (lambdaFrame.atomAt_belongsToFrame U) hSlambda hSmu

/-- All selected evaluation-cell atoms lie in one common Segre frame. -/
theorem exists_commonFrame_for_tensorEvaluationAtoms
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1) :
    ∃ frame : TensorCrossFrame p r q,
      ∀ atom ∈ tensorEvaluationAtoms p hp r hr q hq H hdegree,
        atom.BelongsToFrame frame := by
  exact TensorIncidenceAtom.exists_frame_of_pairwise_disjoint hp hr hq
    (tensorEvaluationAtoms p hp r hr q hq H hdegree)
    (tensorEvaluationAtoms_nonempty p hp r hr q hq H hdegree)
    (tensorEvaluationAtoms_pairwise_disjoint p hp r hr q hq H hdegree)

/-- Exact tensor common-frame theorem: for `p, r, q ≥ 1`, every multiplicative subgroup `H` of
pure-tensor-degree-one sign functions on `F₂^{p×r×q}` has one Segre frame in which every member of
`H` (through its selected set) is measurable. -/
theorem tensorCommonFrame
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1) :
    ∃ frame : TensorCrossFrame p r q,
      ∀ h : H, frame.Measurable (tensorSelectedSet h.1) := by
  obtain ⟨frame, hframe⟩ := exists_commonFrame_for_tensorEvaluationAtoms
    p hp r hr q hq H hdegree
  refine ⟨frame, ?_⟩
  intro h
  apply (frame.measurable_iff_constant_on_atoms (tensorSelectedSet h.1)).2
  intro atom hatom S hS T hT
  let lambda := tensorSubgroupEvaluation H S
  let localFrame := tensorEvaluationCellFrame
    p hp r hr q hq H hdegree lambda
  let selectedAtom := localFrame.atomAt S
  have hcellS : tensorEvaluationCell H lambda S = true := by
    simp [tensorEvaluationCell, lambda]
  have hselected : selectedAtom ∈
      tensorEvaluationAtoms p hp r hr q hq H hdegree := by
    exact ⟨lambda, S, hcellS, rfl⟩
  have hselectedFrame : selectedAtom.BelongsToFrame frame :=
    hframe selectedAtom hselected
  have hSselected : S ∈ selectedAtom.carrier := localFrame.mem_carrier_atomAt S
  have hatomEq : atom = selectedAtom :=
    frame.atom_eq_of_belongsToFrame_of_mem
      hatom hselectedFrame hS hSselected
  have hTselected : T ∈ selectedAtom.carrier := by
    rw [← hatomEq]
    exact hT
  have hlocalConstant :=
    (localFrame.measurable_iff_constant_on_atoms
      (tensorEvaluationCell H lambda)).1
      (tensorEvaluationCellFrame_measurable
        p hp r hr q hq H hdegree lambda)
  have hcellT : tensorEvaluationCell H lambda T = true := by
    rw [← hcellS]
    exact hlocalConstant selectedAtom (localFrame.atomAt_belongsToFrame S)
      T hTselected S hSselected
  have hevalT : tensorSubgroupEvaluation H T = lambda := by
    change decide (tensorSubgroupEvaluation H T = lambda) = true at hcellT
    exact of_decide_eq_true hcellT
  have hvalue : h.1 T = h.1 S := by
    exact congrArg (fun evaluation : H →* Sign => evaluation h) hevalT
  change boolSignEquiv.symm (h.1 S) = boolSignEquiv.symm (h.1 T)
  rw [hvalue]

end
end Grassmann.BilinearForms
