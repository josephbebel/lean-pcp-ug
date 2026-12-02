import Grassmann.BilinearForms.Graph.AssociationScheme
import Grassmann.BilinearForms.Graph.Spectrum
import Grassmann.BilinearForms.Graph.IncidenceUnion
import Grassmann.BilinearForms.Graph.RankEigenspace

/-!
# Boolean degree one on binary bilinear forms

This file states the main theorem of "Boolean Degree-One Functions on Binary Bilinear Forms
Graphs" for `Bool`-valued functions (`binaryBilinearFormsDegreeOne`). The exact classification
`isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross` is stated for sign-valued functions;
the equivalence `boolSignEquiv` between `{false, true}` and `{1, -1}` transfers it, and shows that
every Boolean function of Fourier degree at most one has the affine-hyperplane generalized-cross
presentation. The form of the classification conjectured by Filmus and Ihringer (Conjecture 6.1
of "Boolean degree 1 functions on some classical association schemes"), as compatible unions of
point- and hyperplane-incidence classes, is
`binaryBilinearFormsDegreeOne_iff_compatibleIncidenceUnion`.

The file also states the paper's proposition on rank eigenspaces
(`binaryBilinearFormsRankEigenspaces`): the Fourier characters of matrix rank `r` span a common
eigenspace of every relation in the bilinear-forms association scheme, and the rank-one graph
identifies this space with the standard eigenspace `V_r`.

The paper's main theorem allows a generalized cross or its complement. The statement here needs
no complement, because the class of generalized crosses with arbitrary branch labels is closed
under complement.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Proposition on rank eigenspaces in "Boolean Degree-One Functions on Binary Bilinear Forms
Graphs": for every rank `r` attained by some matrix `A`, the span of the rank-`r` characters lies
in an eigenspace of every rank-class adjacency operator, equals the standard eigenspace `V_r` of
the rank-one graph, and `V₀ ⊕ V₁` consists exactly of the functions with no Fourier coefficient
at rank `≥ 2`. -/
theorem binaryBilinearFormsRankEigenspaces
    (p q r : ℕ) (A : MatrixSpace p q) (hA : A.rank = r) :
    (∀ j : ℕ, bilinearFormsRankCharacterSpace p q r ≤
      Module.End.eigenspace (bilinearFormsAdjacencyOperator p q j)
        (bilinearFormsRankEigenvalue j A)) ∧
      bilinearFormsRankCharacterSpace p q r =
        bilinearFormsStandardEigenspace p q r ∧
      ∀ f : MatrixSpace p q → ℝ,
        (f ∈ bilinearFormsStandardEigenspace p q 0 ⊔
            bilinearFormsStandardEigenspace p q 1 ↔
          ∀ B : MatrixSpace p q, 2 ≤ B.rank → matrixFourierCoeff f B = 0) := by
  constructor
  · intro j
    exact bilinearFormsRankCharacterSpace_le_schemeEigenspace j A hA
  · constructor
    · exact bilinearFormsRankCharacterSpace_eq_standardEigenspace p q r
    · exact mem_bilinearFormsStandardEigenspace_zero_sup_one_iff

/-- A sign function has Boolean matrix degree one iff it lies in `V₀ ⊕ V₁`, the sum of the first
two standard eigenspaces of the bilinear-forms graph. -/
theorem isBooleanMatrixDegreeOne_iff_mem_standardVzeroPlusVone
    {p q : ℕ} (g : MatrixSpace p q → Sign) :
    IsBooleanMatrixDegreeOne g ↔
      (fun T ↦ (g T : ℝ)) ∈ bilinearFormsStandardEigenspace p q 0 ⊔
        bilinearFormsStandardEigenspace p q 1 := by
  rw [mem_bilinearFormsStandardEigenspace_zero_sup_one_iff]
  rfl

/-- The sign equivalence `b ↦ (-1)^b`, sending `false` to `1` and `true` to `-1`. -/
def boolSignEquiv : Bool ≃ Sign where
  toFun b := if b then ⟨-1, Or.inl rfl⟩ else ⟨1, Or.inr rfl⟩
  invFun x := x.1 = -1
  left_inv b := by
    cases b <;> norm_num
  right_inv x := by
    apply Subtype.ext
    rcases x.2 with hx | hx
    · norm_num [hx]
    · norm_num [hx]

/-- The sign lift `(-1)^f = 1 - 2f` of a Boolean matrix function. -/
def boolMatrixSign {p q : ℕ} (f : MatrixSpace p q → Bool) :
    MatrixSpace p q → Sign :=
  fun T ↦ boolSignEquiv (f T)

/-- The real `{0,1}`-valued embedding of a Boolean matrix function. -/
def boolMatrixReal {p q : ℕ} (f : MatrixSpace p q → Bool) :
    MatrixSpace p q → ℝ :=
  fun T ↦ if f T then 1 else 0

/-- Pointwise, the sign lift is `1 - 2f` in terms of the real `{0,1}` embedding. -/
theorem boolMatrixSign_coe_eq_one_sub_two_mul_boolMatrixReal
    {p q : ℕ} (f : MatrixSpace p q → Bool) (T : MatrixSpace p q) :
    (boolMatrixSign f T : ℝ) = 1 - 2 * boolMatrixReal f T := by
  cases h : f T <;> norm_num [boolMatrixSign, boolMatrixReal, boolSignEquiv, h]

/-- At every nonzero matrix frequency, the Fourier coefficient of the sign lift is `-2` times
that of the `{0,1}` embedding. So the change of codomain affects only the rank-zero
coefficient. -/
theorem matrixFourierCoeff_boolMatrixSign_eq_neg_two_mul
    {p q : ℕ} (f : MatrixSpace p q → Bool) (A : MatrixSpace p q) (hA : A ≠ 0) :
    matrixFourierCoeff (fun T ↦ (boolMatrixSign f T : ℝ)) A =
      -2 * matrixFourierCoeff (boolMatrixReal f) A := by
  unfold matrixFourierCoeff
  rw [show (fun T ↦ (boolMatrixSign f T : ℝ) * matrixCharacter A T) =
      fun T ↦ (1 - 2 * boolMatrixReal f T) * matrixCharacter A T by
    funext T
    rw [boolMatrixSign_coe_eq_one_sub_two_mul_boolMatrixReal]]
  rw [show (fun T ↦ (1 - 2 * boolMatrixReal f T) * matrixCharacter A T) =
      fun T ↦ matrixCharacter A T -
        2 * (boolMatrixReal f T * matrixCharacter A T) by
    funext T
    ring]
  rw [Probability.avg_sub, Probability.avg_mul_left, avg_matrixCharacter_eq_zero_of_ne_zero hA]
  ring

/-- Fourier degree at most one for a `{0,1}`-valued matrix function: every Fourier coefficient
of `boolMatrixReal f` at a matrix of rank `≥ 2` vanishes. -/
def IsZeroOneMatrixDegreeOne {p q : ℕ} (f : MatrixSpace p q → Bool) : Prop :=
  ∀ A : MatrixSpace p q, 2 ≤ A.rank → matrixFourierCoeff (boolMatrixReal f) A = 0

/-- The `{0,1}` degree-one condition is equivalent to Boolean matrix degree one of the sign
lift. -/
theorem isZeroOneMatrixDegreeOne_iff_signDegreeOne
    {p q : ℕ} (f : MatrixSpace p q → Bool) :
    IsZeroOneMatrixDegreeOne f ↔ IsBooleanMatrixDegreeOne (boolMatrixSign f) := by
  constructor
  · intro hdegree A hrank
    have hA : A ≠ 0 := by
      intro hzero
      subst A
      norm_num at hrank
    rw [matrixFourierCoeff_boolMatrixSign_eq_neg_two_mul f A hA, hdegree A hrank]
    norm_num
  · intro hdegree A hrank
    have hA : A ≠ 0 := by
      intro hzero
      subst A
      norm_num at hrank
    have hsign := hdegree A hrank
    rw [matrixFourierCoeff_boolMatrixSign_eq_neg_two_mul f A hA] at hsign
    linarith

/-- A Boolean matrix function has the geometric generalized-cross form when it is the Boolean
decoding of a sign-valued geometric cross. -/
def IsZeroOneGeometricGeneralizedCross {p q : ℕ}
    (f : MatrixSpace p q → Bool) : Prop :=
  ∃ G : GeometricCross p q, ∀ T, f T = boolSignEquiv.symm (G T)

/-- Main Theorem of "Boolean Degree-One Functions on Binary Bilinear Forms Graphs": for `p ≥ 1`
and every `q`, a Boolean function on `F₂^{p×q}` has Fourier degree at most one iff it has the
affine-hyperplane generalized-cross presentation. -/
theorem binaryBilinearFormsDegreeOne
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (f : MatrixSpace p q → Bool) :
    IsZeroOneMatrixDegreeOne f ↔ IsZeroOneGeometricGeneralizedCross f := by
  constructor
  · intro hdegree
    have hsignDegree : IsBooleanMatrixDegreeOne (boolMatrixSign f) :=
      (isZeroOneMatrixDegreeOne_iff_signDegreeOne f).1 hdegree
    have hgeometric : IsGeometricGeneralizedCross (boolMatrixSign f) :=
      (isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross
        p hp q (boolMatrixSign f)).1 hsignDegree
    rcases hgeometric with ⟨G, hG⟩
    refine ⟨G, ?_⟩
    intro T
    apply boolSignEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact hG T
  · rintro ⟨G, hG⟩
    apply (isZeroOneMatrixDegreeOne_iff_signDegreeOne f).2
    apply (isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross
      p hp q (boolMatrixSign f)).2
    refine ⟨G, ?_⟩
    intro T
    apply boolSignEquiv.symm.injective
    change boolSignEquiv.symm (boolSignEquiv (f T)) = _
    rw [Equiv.symm_apply_apply]
    exact hG T

/-- A Boolean matrix function is the indicator of a compatible union of point- and
hyperplane-incidence classes (`CompatibleIncidenceUnion`). -/
def IsZeroOneCompatibleIncidenceUnion {p q : ℕ}
    (f : MatrixSpace p q → Bool) : Prop :=
  ∃ data : CompatibleIncidenceUnion p q,
    ∀ T, f T = boolSignEquiv.symm (data.eval T)

/-- The Filmus–Ihringer form of the classification: for `p, q ≥ 1`, the Boolean degree-one
functions on the binary bilinear forms graph are exactly the compatible unions of point- and
hyperplane-incidence classes. -/
theorem binaryBilinearFormsDegreeOne_iff_compatibleIncidenceUnion
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (f : MatrixSpace p q → Bool) :
    IsZeroOneMatrixDegreeOne f ↔ IsZeroOneCompatibleIncidenceUnion f := by
  constructor
  · intro hdegree
    have hgeometric : IsGeometricGeneralizedCross (boolMatrixSign f) :=
      (isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross
        p hp q (boolMatrixSign f)).1
        ((isZeroOneMatrixDegreeOne_iff_signDegreeOne f).1 hdegree)
    have hincidence : IsCompatibleIncidenceUnion (boolMatrixSign f) :=
      (isCompatibleIncidenceUnion_iff_isGeometricGeneralizedCross
        p hp q hq (boolMatrixSign f)).2 hgeometric
    rcases hincidence with ⟨data, hdata⟩
    refine ⟨data, ?_⟩
    intro T
    apply boolSignEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact hdata T
  · rintro ⟨data, hdata⟩
    have hincidence : IsCompatibleIncidenceUnion (boolMatrixSign f) := by
      refine ⟨data, ?_⟩
      intro T
      apply boolSignEquiv.symm.injective
      change boolSignEquiv.symm (boolSignEquiv (f T)) = _
      rw [Equiv.symm_apply_apply]
      exact hdata T
    have hgeometric : IsGeometricGeneralizedCross (boolMatrixSign f) :=
      (isCompatibleIncidenceUnion_iff_isGeometricGeneralizedCross
        p hp q hq (boolMatrixSign f)).1 hincidence
    exact (isZeroOneMatrixDegreeOne_iff_signDegreeOne f).2
      ((isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross
        p hp q (boolMatrixSign f)).2 hgeometric)

end
end Grassmann.BilinearForms
