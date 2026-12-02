import Grassmann.BilinearForms.Fano.Affine.GlobalRowSeparation
import Grassmann.BilinearForms.Fano.Affine.SemanticRowPattern

/-!
# Minimum-distance decoding of affine Fano row patterns

The active points of the semantic row normal forms of the jointly selected plane crosses
(`fanoAffineJointSemanticActivePoints`) define a binary pattern on the Fano plane-point
incidences. Each of the eight row functionals `a ∈ F₂³` defines the codeword `x ↦ [⟨a, x⟩ = 1]`;
the zero functional gives the all-inactive pattern of rowless crosses. Distinct codewords differ
on exactly `4/7` of the incidences. This file measures the disagreement of the local pattern
with each codeword, chooses a minimizer `fanoAffineJointDecodedRowNormal`, and proves that every
functional with disagreement below `2/7`, half the separation, is the decoded one.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- Density of the Fano plane-point incidences at which the semantic active pattern of the
jointly selected crosses differs from the codeword `x ↦ [⟨a, x⟩ = 1]` of `a`. -/
def fanoAffineJointActivePatternDisagreementRate
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
          (dotProduct a x.1.1 = 1)
      then 1 else 0))

/-- The disagreement with the zero codeword is the density of semantic active incidences. -/
theorem fanoAffineJointActivePatternDisagreementRate_zero
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointActivePatternDisagreementRate g localCross 0 =
      fanoAffineJointSemanticActiveIncidenceRate g localCross := by
  unfold fanoAffineJointActivePatternDisagreementRate
    fanoAffineJointSemanticActiveIncidenceRate
  apply Probability.avg_eq_of_const
  intro n
  unfold Probability.avg
  rw [card_fanoPlanePoint, Finset.sum_boole]
  have hfilter :
      (Finset.univ.filter fun x : FanoPlanePoint n ↦
        (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
          (dotProduct (0 : Fin 3 → F2) x.1.1 = 1)) =
        fanoAffineJointSemanticActivePoints g localCross n := by
    ext x
    simp
  rw [hfilter]
  simp

/-- The sum `a + b` of two distinct vectors of `F₂³`, as a nonzero vector. -/
def fanoAmbientNormalDifference (a b : Fin 3 → F2) (hab : a ≠ b) :
    NonzeroVector 3 :=
  ⟨a + b, by
    intro hzero
    apply hab
    funext i
    have hi := congrFun hzero i
    change a i + b i = 0 at hi
    exact (f2_add_eq_zero_iff_eq _ _).mp hi⟩

/-- For distinct `a, b ∈ F₂³` and nonzero `x`, the conditions `⟨a, x⟩ = 1` and `⟨b, x⟩ = 1`
differ iff `⟨a + b, x⟩ = 1`. -/
theorem fanoAmbientRowActive_ne_iff_difference_active
    (a b : Fin 3 → F2) (hab : a ≠ b) (x : NonzeroVector 3) :
    (dotProduct a x.1 = 1) ≠ (dotProduct b x.1 = 1) ↔
      dotProduct (fanoAmbientNormalDifference a b hab).1 x.1 = 1 := by
  have hsum : dotProduct (a + b) x.1 =
      dotProduct a x.1 + dotProduct b x.1 := by
    rw [dotProduct_comm (a + b) x.1, dotProduct_add,
      dotProduct_comm x.1 a, dotProduct_comm x.1 b]
  change (dotProduct a x.1 = 1) ≠ (dotProduct b x.1 = 1) ↔
    dotProduct (a + b) x.1 = 1
  rw [hsum]
  rcases f2_eq_zero_or_one (dotProduct a x.1) with ha | ha <;>
    rcases f2_eq_zero_or_one (dotProduct b x.1) with hb | hb <;>
    simp [ha, hb]

/-- Density, over Fano planes and then their points, of the incidences at which the codewords of
`a` and `b` differ. -/
def fanoAmbientRowPatternDisagreementRate (a b : Fin 3 → F2) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if (dotProduct a x.1.1 = 1) ≠ (dotProduct b x.1.1 = 1)
      then 1 else 0))

/-- Any two distinct codewords of the eight-word Fano row code differ on exactly `4/7` of the
incidences. -/
theorem fanoAmbientRowPatternDisagreementRate_eq_four_sevenths
    (a b : Fin 3 → F2) (hab : a ≠ b) :
    fanoAmbientRowPatternDisagreementRate a b = (4 : ℝ) / 7 := by
  unfold fanoAmbientRowPatternDisagreementRate
  simp_rw [fanoAmbientRowActive_ne_iff_difference_active a b hab]
  exact fanoGlobalRowActiveIncidenceRate_eq_four_sevenths
    (fanoAmbientNormalDifference a b hab)

/-- Triangle inequality on Fano plane-point incidences: the distance between two codewords is at
most the sum of their distances to the semantic active pattern. -/
theorem fanoAmbientRowPatternDisagreementRate_le_activePatternDisagreementRates_add
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a b : Fin 3 → F2) :
    fanoAmbientRowPatternDisagreementRate a b ≤
      fanoAffineJointActivePatternDisagreementRate g localCross a +
        fanoAffineJointActivePatternDisagreementRate g localCross b := by
  unfold fanoAmbientRowPatternDisagreementRate
  unfold fanoAffineJointActivePatternDisagreementRate
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if (dotProduct a x.1.1 = 1) ≠ (dotProduct b x.1.1 = 1)
          then 1 else 0)) ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
              (if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
                  (dotProduct a x.1.1 = 1) then 1 else 0) +
                (if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
                  (dotProduct b x.1.1 = 1) then 1 else 0))) := by
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro x
      by_cases ha : dotProduct a x.1.1 = 1 <;>
        by_cases hb : dotProduct b x.1.1 = 1 <;>
          by_cases hlocal : x ∈ fanoAffineJointSemanticActivePoints g localCross n <;>
            simp [ha, hb, hlocal]
    _ = Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
                (dotProduct a x.1.1 = 1) then 1 else 0)) +
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            if (x ∈ fanoAffineJointSemanticActivePoints g localCross n) ≠
                (dotProduct b x.1.1 = 1) then 1 else 0)) := by
      simp_rw [Probability.avg_add]

/-- For distinct `a, b`, the disagreements of their codewords with the semantic active pattern
sum to at least `4/7`. -/
theorem four_sevenths_le_activePatternDisagreementRates_add
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a b : Fin 3 → F2) (hab : a ≠ b) :
    (4 : ℝ) / 7 ≤
      fanoAffineJointActivePatternDisagreementRate g localCross a +
        fanoAffineJointActivePatternDisagreementRate g localCross b := by
  rw [← fanoAmbientRowPatternDisagreementRate_eq_four_sevenths a b hab]
  exact
    fanoAmbientRowPatternDisagreementRate_le_activePatternDisagreementRates_add
      g localCross a b

/-- Uniqueness below half the separation: two functionals whose codewords each disagree with the
semantic active pattern on less than `2/7` of the incidences are equal. -/
theorem eq_of_activePatternDisagreementRates_lt_two_sevenths
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a b : Fin 3 → F2)
    (ha : fanoAffineJointActivePatternDisagreementRate g localCross a <
      (2 : ℝ) / 7)
    (hb : fanoAffineJointActivePatternDisagreementRate g localCross b <
      (2 : ℝ) / 7) :
    a = b := by
  by_contra hab
  have hsep := four_sevenths_le_activePatternDisagreementRates_add
    g localCross a b hab
  linarith

/-- Some functional among the eight elements of `F₂³` minimizes the disagreement with the
semantic active pattern. -/
theorem exists_fanoAffineJointActivePatternMinimizer
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ∃ a : Fin 3 → F2, ∀ b : Fin 3 → F2,
      fanoAffineJointActivePatternDisagreementRate g localCross a ≤
        fanoAffineJointActivePatternDisagreementRate g localCross b := by
  obtain ⟨a, _ha, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin 3 → F2))
    (fanoAffineJointActivePatternDisagreementRate g localCross)
    Finset.univ_nonempty
  exact ⟨a, fun b ↦ hmin b (Finset.mem_univ b)⟩

/-- A row functional of minimum disagreement with the semantic active pattern. It may be zero,
which corresponds to all plane crosses being rowless. -/
def fanoAffineJointDecodedRowNormal
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Fin 3 → F2 :=
  Classical.choose (exists_fanoAffineJointActivePatternMinimizer g localCross)

/-- The decoded row functional has disagreement at most that of any functional `a`. -/
theorem fanoAffineJointDecodedRowNormal_minimizes
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2) :
    fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) ≤
      fanoAffineJointActivePatternDisagreementRate g localCross a :=
  (Classical.choose_spec
    (exists_fanoAffineJointActivePatternMinimizer g localCross)) a

/-- Every functional `a` distinct from the decoded one has disagreement at least
`4/7` minus the disagreement of the decoded functional. -/
theorem four_sevenths_sub_decodedError_le_activePatternDisagreementRate_of_ne
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2)
    (ha : a ≠ fanoAffineJointDecodedRowNormal g localCross) :
    (4 : ℝ) / 7 -
        fanoAffineJointActivePatternDisagreementRate g localCross
          (fanoAffineJointDecodedRowNormal g localCross) ≤
      fanoAffineJointActivePatternDisagreementRate g localCross a := by
  have hsep := four_sevenths_le_activePatternDisagreementRates_add
    g localCross a (fanoAffineJointDecodedRowNormal g localCross) ha
  linarith

/-- A functional whose disagreement is less than `4/7` minus that of the decoded functional is
the decoded functional. -/
theorem eq_fanoAffineJointDecodedRowNormal_of_activePatternDisagreementRate_lt_margin
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2)
    (ha : fanoAffineJointActivePatternDisagreementRate g localCross a <
      (4 : ℝ) / 7 -
        fanoAffineJointActivePatternDisagreementRate g localCross
          (fanoAffineJointDecodedRowNormal g localCross)) :
    a = fanoAffineJointDecodedRowNormal g localCross := by
  by_contra hne
  exact (not_lt_of_ge
    (four_sevenths_sub_decodedError_le_activePatternDisagreementRate_of_ne
      g localCross a hne)) ha

/-- A functional whose disagreement with the semantic active pattern is less than `2/7` is the
decoded functional. -/
theorem eq_fanoAffineJointDecodedRowNormal_of_activePatternDisagreementRate_lt
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : Fin 3 → F2)
    (ha : fanoAffineJointActivePatternDisagreementRate g localCross a <
      (2 : ℝ) / 7) :
    a = fanoAffineJointDecodedRowNormal g localCross := by
  apply eq_of_activePatternDisagreementRates_lt_two_sevenths g localCross
  · exact ha
  · exact (fanoAffineJointDecodedRowNormal_minimizes g localCross a).trans_lt ha

/-- If the semantic active incidences have density less than `2/7`, the decoded row functional
is zero. -/
theorem fanoAffineJointDecodedRowNormal_eq_zero_of_semanticActiveIncidenceRate_lt
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hactive : fanoAffineJointSemanticActiveIncidenceRate g localCross <
      (2 : ℝ) / 7) :
    fanoAffineJointDecodedRowNormal g localCross = 0 := by
  symm
  apply eq_fanoAffineJointDecodedRowNormal_of_activePatternDisagreementRate_lt
  rw [fanoAffineJointActivePatternDisagreementRate_zero]
  exact hactive

end
end Grassmann.BilinearForms
