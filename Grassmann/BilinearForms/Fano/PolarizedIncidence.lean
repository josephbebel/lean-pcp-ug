import Grassmann.BilinearForms.Fano.ProfileClassification
import Probability.Average.Fubini

/-!
# Quantitative polarization on Fano incidences

This file is part of the Fano-plane localization for three row coordinates.  At least two thirds of
the Fano incidences are not row-aligned (each plane has at most one row-aligned point), and by the
finite Markov inequality at most `averageResidual / threshold` of them have conditional residual at
least `threshold`.  Consequently, when the average conditional residual is below `threshold / 3`,
some Fano point lies on two distinct planes whose local crosses are not row-aligned there and have
residual below `threshold`, so that the constant-or-column classification of their conditional
profiles is strongly polarized.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- Squared residual of a cross from its conditional expectation along one
nonzero row direction. -/
def conditionalResidual {p q : ℕ} (G : Cross p q) (x : NonzeroVector p) : ℝ :=
  Probability.avg (fun T : MatrixSpace p q ↦
    (((G T : Sign) : ℝ) -
      conditionalRowAverage x.1 (fun S ↦ ((G S : Sign) : ℝ))
        (rowReadout x.1 T)) ^ 2)

/-- Conditional residuals are nonnegative. -/
theorem conditionalResidual_nonneg {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) :
    0 ≤ G.conditionalResidual x := by
  unfold conditionalResidual
  apply Probability.avg_nonneg
  intro T
  positivity

/-- The conditional residual is exactly the polarization deficit of the
conditional profile. -/
theorem conditionalResidual_eq_one_sub_avg_sq {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) :
    G.conditionalResidual x =
      Probability.avg (fun z : Fin q → F2 ↦
        1 - conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z ^ 2) := by
  unfold conditionalResidual
  exact avg_sq_sub_conditionalRowAverage_comp_sign_eq_one_sub_avg_sq
    x (fun T ↦ G T)

/-- At an incidence that is not row-aligned and has conditional residual below `1/2`, the
conditional profile is either constant, or affine Walsh `a + β · χ_v` in the column direction `v`
of the cross with `1/2 ≤ |a|` or `1/2 ≤ |β|`. -/
theorem conditionalProfile_constant_or_polarizedAffine_of_residual_lt_half
    {p q : ℕ} (G : Cross p q) (x : NonzeroVector p)
    (hnotAligned : G.rowDirection? ≠ some x)
    (hresidual : G.conditionalResidual x < (1 : ℝ) / 2) :
    (∃ a : ℝ, ∀ z : Fin q → F2,
      conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z = a) ∨
      ∃ v : NonzeroVector q, ∃ a beta : ℝ,
        G.columnDirection? = some v ∧
          (∀ z : Fin q → F2,
            conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
              a + beta * f2Sign (dotProduct v.1 z)) ∧
          ((1 : ℝ) / 2 ≤ |a| ∨ (1 : ℝ) / 2 ≤ |beta|) := by
  rcases G.conditionalProfile_constant_or_affine_of_not_rowAligned x hnotAligned with
    hconstant | ⟨v, a, beta, hdirection, hprofile⟩
  · exact Or.inl hconstant
  · right
    refine ⟨v, a, beta, hdirection, hprofile, ?_⟩
    apply abs_offset_or_abs_coefficient_ge_half_of_affineWalsh_deficit_le_half
    apply le_of_lt
    calc
      Probability.avg (fun z : Fin q → F2 ↦
          1 - (a + beta * f2Sign (dotProduct v.1 z)) ^ 2) =
          Probability.avg (fun z : Fin q → F2 ↦
            1 - conditionalRowAverage x.1
              (fun T ↦ ((G T : Sign) : ℝ)) z ^ 2) := by
        apply congrArg Probability.avg
        funext z
        rw [hprofile z]
      _ = G.conditionalResidual x := by
        rw [conditionalResidual_eq_one_sub_avg_sq]
      _ < (1 : ℝ) / 2 := hresidual

/-- Average conditional residual over the twenty-one plane-point incidences
of the Fano plane. -/
def fanoAverageConditionalResidual {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      (localCross n).conditionalResidual x.1))

/-- Incidence rate at which the conditional residual exceeds a threshold. -/
def fanoPoorlyPolarizedIncidenceRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if threshold ≤ (localCross n).conditionalResidual x.1 then 1 else 0))

/-- Incidence rate that is simultaneously non-row-aligned and below the
conditional-residual threshold. -/
def fanoGoodNonRowAlignedIncidenceRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if (localCross n).rowDirection? ≠ some x.1 ∧
          (localCross n).conditionalResidual x.1 < threshold then
        1
      else
        0))

/-- Fraction of the three planes through a fixed Fano point for which the
point is non-row-aligned and has small conditional residual. -/
def fanoGoodNonRowAlignedAtPointRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fun n : FanoPlanesThroughPoint x ↦
    if (localCross n.1).rowDirection? ≠ some x ∧
        (localCross n.1).conditionalResidual x < threshold then
      1
    else
      0)

/-- Plane-first and point-first averages of the good-incidence event agree
exactly under Fano incidence Fubini. -/
theorem fanoGoodNonRowAlignedIncidenceRate_eq_avg_atPointRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ) :
    fanoGoodNonRowAlignedIncidenceRate localCross threshold =
      Probability.avg (fun x : NonzeroVector 3 ↦
        fanoGoodNonRowAlignedAtPointRate localCross threshold x) := by
  unfold fanoGoodNonRowAlignedIncidenceRate fanoGoodNonRowAlignedAtPointRate
  exact avg_avg_fanoIncidence_comm (fun n x ↦
    if (localCross n).rowDirection? ≠ some x.1 ∧
        (localCross n).conditionalResidual x.1 < threshold then
      1
    else
      0)

/-- Some Fano point has at least the global average good-incidence rate among
its three incident planes. -/
theorem exists_fanoPoint_with_globalGoodRate_le_atPointRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ) :
    ∃ x : NonzeroVector 3,
      fanoGoodNonRowAlignedIncidenceRate localCross threshold ≤
        fanoGoodNonRowAlignedAtPointRate localCross threshold x := by
  let pointRate : NonzeroVector 3 → ℝ := fun x ↦
    fanoGoodNonRowAlignedAtPointRate localCross threshold x
  obtain ⟨x, hx⟩ := exists_le_avg (fun y ↦ -pointRate y)
  refine ⟨x, ?_⟩
  rw [fanoGoodNonRowAlignedIncidenceRate_eq_avg_atPointRate]
  change Probability.avg pointRate ≤ pointRate x
  have hnegAverage : Probability.avg (fun y ↦ -pointRate y) = -Probability.avg pointRate := by
    rw [show (fun y ↦ -pointRate y) = fun y ↦ (-1 : ℝ) * pointRate y by
      funext y
      ring]
    rw [Probability.avg_mul_left]
    ring
  rw [hnegAverage] at hx
  linarith

/-- Finite Markov inequality: for `threshold > 0`, the rate of Fano incidences with conditional
residual at least `threshold` is at most the average conditional residual divided by `threshold`.
-/
theorem fanoPoorlyPolarizedIncidenceRate_le {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    fanoPoorlyPolarizedIncidenceRate localCross threshold ≤
      fanoAverageConditionalResidual localCross / threshold := by
  unfold fanoPoorlyPolarizedIncidenceRate fanoAverageConditionalResidual
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if threshold ≤ (localCross n).conditionalResidual x.1 then 1 else 0)) ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            (localCross n).conditionalResidual x.1) / threshold) := by
      apply Probability.avg_le_avg
      intro n
      let residual : FanoPlanePoint n → ℝ := fun x ↦
        (localCross n).conditionalResidual x.1
      have hresidual : ∀ x, 0 ≤ residual x := by
        intro x
        exact conditionalResidual_nonneg (localCross n) x.1
      exact Probability.avg_indicator_ge_le_div_avg residual hresidual
        threshold hthreshold
    _ = Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            (localCross n).conditionalResidual x.1)) / threshold := by
      let planeResidual : NonzeroVector 3 → ℝ := fun n ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          (localCross n).conditionalResidual x.1)
      change Probability.avg (fun n ↦ planeResidual n / threshold) =
        Probability.avg planeResidual / threshold
      calc
        Probability.avg (fun n ↦ planeResidual n / threshold) =
            Probability.avg (fun n ↦ threshold⁻¹ * planeResidual n) := by
          congr 1
          funext n
          rw [div_eq_inv_mul]
        _ = threshold⁻¹ * Probability.avg planeResidual :=
          Probability.avg_mul_left threshold⁻¹ planeResidual
        _ = Probability.avg planeResidual / threshold := by
          rw [div_eq_inv_mul]

/-- For `threshold > 0`, at least `2/3 - averageResidual / threshold` of all Fano incidences are
not row-aligned and have conditional residual below `threshold`: each plane has at most one
row-aligned point, and Markov's inequality bounds the incidences with large residual. -/
theorem two_thirds_sub_residual_le_fanoGoodNonRowAlignedIncidenceRate
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    (2 : ℝ) / 3 - fanoAverageConditionalResidual localCross / threshold ≤
      fanoGoodNonRowAlignedIncidenceRate localCross threshold := by
  have hsplit :
      fanoNonRowAlignedIncidenceRate localCross ≤
        fanoGoodNonRowAlignedIncidenceRate localCross threshold +
          fanoPoorlyPolarizedIncidenceRate localCross threshold := by
    unfold fanoNonRowAlignedIncidenceRate fanoGoodNonRowAlignedIncidenceRate
      fanoPoorlyPolarizedIncidenceRate
    calc
      Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            if (localCross n).rowDirection? ≠ some x.1 then 1 else 0)) ≤
          Probability.avg (fun n : NonzeroVector 3 ↦
            Probability.avg (fun x : FanoPlanePoint n ↦
              (if (localCross n).rowDirection? ≠ some x.1 ∧
                  (localCross n).conditionalResidual x.1 < threshold then 1 else 0) +
                (if threshold ≤ (localCross n).conditionalResidual x.1 then
                  1
                else
                  0))) := by
        apply Probability.avg_le_avg
        intro n
        apply Probability.avg_le_avg
        intro x
        by_cases haligned : (localCross n).rowDirection? ≠ some x.1
        · by_cases hbad : threshold ≤ (localCross n).conditionalResidual x.1
          · have hnotGood : ¬(localCross n).conditionalResidual x.1 < threshold :=
              not_lt_of_ge hbad
            simp [haligned, hbad, hnotGood]
          · have hgood : (localCross n).conditionalResidual x.1 < threshold :=
              lt_of_not_ge hbad
            simp [haligned, hgood, hbad]
        · by_cases hbad : threshold ≤ (localCross n).conditionalResidual x.1
          · simp [haligned, hbad]
          · simp [haligned, hbad]
      _ = Probability.avg (fun n : NonzeroVector 3 ↦
            Probability.avg (fun x : FanoPlanePoint n ↦
              if (localCross n).rowDirection? ≠ some x.1 ∧
                  (localCross n).conditionalResidual x.1 < threshold then 1 else 0)) +
          Probability.avg (fun n : NonzeroVector 3 ↦
            Probability.avg (fun x : FanoPlanePoint n ↦
              if threshold ≤ (localCross n).conditionalResidual x.1 then
                1
              else
                0)) := by
        simp only [Probability.avg_add]
  have hnonaligned := two_thirds_le_fanoNonRowAlignedIncidenceRate localCross
  have hmarkov := fanoPoorlyPolarizedIncidenceRate_le
    localCross threshold hthreshold
  linarith

/-- If the mean residual is less than one third of the chosen threshold,
some Fano point has good incidences on strictly more than one third of its
three incident planes. -/
theorem exists_fanoPoint_one_third_lt_goodAtPointRate_of_residual_lt
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (threshold : ℝ) (hthreshold : 0 < threshold)
    (hresidual : fanoAverageConditionalResidual localCross < threshold / 3) :
    ∃ x : NonzeroVector 3,
      (1 : ℝ) / 3 <
        fanoGoodNonRowAlignedAtPointRate localCross threshold x := by
  obtain ⟨x, hx⟩ := exists_fanoPoint_with_globalGoodRate_le_atPointRate
    localCross threshold
  refine ⟨x, ?_⟩
  have hglobal :=
    two_thirds_sub_residual_le_fanoGoodNonRowAlignedIncidenceRate
      localCross threshold hthreshold
  have hquotient :
      fanoAverageConditionalResidual localCross / threshold < (1 : ℝ) / 3 := by
    apply (div_lt_iff₀ hthreshold).2
    nlinarith
  linarith

/-- If the average residual is below `threshold / 3`, some Fano point `x` lies on at least two
planes whose local crosses are not row-aligned at `x` and have conditional residual below
`threshold` there. -/
theorem exists_fanoPoint_with_two_goodPlanes_of_residual_lt
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (threshold : ℝ) (hthreshold : 0 < threshold)
    (hresidual : fanoAverageConditionalResidual localCross < threshold / 3) :
    ∃ x : NonzeroVector 3,
      2 ≤ (Finset.univ.filter (fun n : FanoPlanesThroughPoint x ↦
        (localCross n.1).rowDirection? ≠ some x ∧
          (localCross n.1).conditionalResidual x < threshold)).card := by
  obtain ⟨x, hx⟩ :=
    exists_fanoPoint_one_third_lt_goodAtPointRate_of_residual_lt
      localCross threshold hthreshold hresidual
  refine ⟨x, ?_⟩
  unfold fanoGoodNonRowAlignedAtPointRate Probability.avg at hx
  rw [card_fanoPlanesThroughPoint, Finset.sum_boole] at hx
  have hcardReal :
      (1 : ℝ) < ((Finset.univ.filter (fun n : FanoPlanesThroughPoint x ↦
        (localCross n.1).rowDirection? ≠ some x ∧
          (localCross n.1).conditionalResidual x < threshold)).card : ℝ) := by
    nlinarith
  have hcard :
      1 < (Finset.univ.filter (fun n : FanoPlanesThroughPoint x ↦
        (localCross n.1).rowDirection? ≠ some x ∧
          (localCross n.1).conditionalResidual x < threshold)).card := by
    exact_mod_cast hcardReal
  omega

/-- Pair form of `exists_fanoPoint_with_two_goodPlanes_of_residual_lt`: if the average residual
is below `threshold / 3`, there are a Fano point `x` and two distinct planes through `x` whose local
crosses are not row-aligned at `x` and have conditional residual below `threshold` there. -/
theorem exists_two_distinct_goodPlanes_through_fanoPoint_of_residual_lt
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (threshold : ℝ) (hthreshold : 0 < threshold)
    (hresidual : fanoAverageConditionalResidual localCross < threshold / 3) :
    ∃ x : NonzeroVector 3, ∃ n m : FanoPlanesThroughPoint x,
      n ≠ m ∧
        ((localCross n.1).rowDirection? ≠ some x ∧
          (localCross n.1).conditionalResidual x < threshold) ∧
        ((localCross m.1).rowDirection? ≠ some x ∧
          (localCross m.1).conditionalResidual x < threshold) := by
  obtain ⟨x, hcard⟩ := exists_fanoPoint_with_two_goodPlanes_of_residual_lt
    localCross threshold hthreshold hresidual
  let goodPlanes : Finset (FanoPlanesThroughPoint x) :=
    Finset.univ.filter (fun n ↦
      (localCross n.1).rowDirection? ≠ some x ∧
        (localCross n.1).conditionalResidual x < threshold)
  have hone : 1 < goodPlanes.card := by
    change 1 < (Finset.univ.filter (fun n : FanoPlanesThroughPoint x ↦
      (localCross n.1).rowDirection? ≠ some x ∧
        (localCross n.1).conditionalResidual x < threshold)).card
    omega
  obtain ⟨n, hn, m, hm, hnm⟩ := Finset.one_lt_card.mp hone
  refine ⟨x, n, m, hnm, ?_, ?_⟩
  · simpa [goodPlanes] using hn
  · simpa [goodPlanes] using hm

/-- At threshold `1/2`, at least `2/3 - 2ε` of the Fano incidences are not row-aligned and have
conditional residual below `1/2`, where `ε` is the average conditional residual. -/
theorem two_thirds_sub_two_mul_residual_le_fanoGoodNonRowAlignedIncidenceRate
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q) :
    (2 : ℝ) / 3 - 2 * fanoAverageConditionalResidual localCross ≤
      fanoGoodNonRowAlignedIncidenceRate localCross (1 / 2) := by
  have h := two_thirds_sub_residual_le_fanoGoodNonRowAlignedIncidenceRate
    localCross (1 / 2) (by norm_num)
  have hresidual :
      fanoAverageConditionalResidual localCross / (1 / 2) =
        2 * fanoAverageConditionalResidual localCross := by
    ring
  rw [← hresidual]
  exact h

end Cross

end
end Grassmann.BilinearForms
