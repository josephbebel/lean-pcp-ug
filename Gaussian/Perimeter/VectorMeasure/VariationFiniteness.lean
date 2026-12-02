import Gaussian.Perimeter.VectorMeasure.Variation
import ForMathlib.MeasureTheory.FinpartitionMeasure
import Gaussian.Perimeter.VectorMeasure.Coord
import ForMathlib.MeasureTheory.SignedMeasure.Bounds
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# Finiteness of finite-dimensional total variation from coordinate domination

Let `D : VectorMeasure α (Fin n → ℝ)` be assembled from coordinate signed measures `s i`
(`VectorMeasure.ofCoordSignedMeasures`). If `|s i t| ≤ μ i t` on measurable sets `t` for measures
`μ i`, then the total variation of `D` satisfies `|D| t ≤ ∑ i, μ i t`
(`totalVariation_apply_le_sum_coord`); in particular `|D|` is finite when every `μ i` is
(`totalVariation_univ_ne_top_of_coord_dom`), and `|D| ≤ n • P` when each `|s i| ≤ P`
(`totalVariation_le_nsmul_of_coord_dom`). These lemmas are used in
`Gaussian.Perimeter.GaussGreenFromCoord`.
-/

namespace Gaussian

open scoped BigOperators
open _root_.MeasureTheory

noncomputable section

namespace VectorVariation
open ForMathlib

variable {α : Type*} [MeasurableSpace α]
variable {n : ℕ}

private lemma sqrt_sum_sq_le_sum_abs (x : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, (x i) ^ 2) ≤ ∑ i : Fin n, |x i| := by
  classical
  -- Use `∑ (|x|)^2 ≤ (∑ |x|)^2`.
  have hsq :
      (∑ i : Fin n, (x i) ^ 2) ≤ (∑ i : Fin n, |x i|) ^ 2 := by
    simpa [pow_two] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => |x i|) (by intro i hi; exact abs_nonneg _))
  have hnonneg : 0 ≤ (∑ i : Fin n, |x i|) := by
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  exact sqrt_le_of_sq_le hnonneg (by simpa [pow_two] using hsq)

private lemma ennreal_ofReal_sqrt_sum_sq_le_sum_ofReal_abs (x : Fin n → ℝ) :
    ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (x i) ^ 2)) ≤ ∑ i : Fin n, ENNReal.ofReal |x i| := by
  classical
  have h :=
    ENNReal.ofReal_le_ofReal (sqrt_sum_sq_le_sum_abs (n := n) x)
  -- Rewrite `ofReal (∑ |x i|)` as `∑ ofReal |x i|`.
  have hofReal_sum :
      ENNReal.ofReal (∑ i : Fin n, |x i|) = ∑ i : Fin n, ENNReal.ofReal |x i| := by
    simpa using
      (ENNReal.ofReal_sum_of_nonneg (s := (Finset.univ : Finset (Fin n))) (f := fun i => |x i|)
        (by intro i hi; exact abs_nonneg _))
  exact h.trans_eq (by simp only [hofReal_sum])

/-- If each coordinate signed measure satisfies `|s i t| ≤ μ i t` on measurable sets and every
`μ i` is finite, then the total variation of `ofCoordSignedMeasures s` is finite. -/
theorem totalVariation_univ_ne_top_of_coord_dom
    (sCoordSM : Fin n → MeasureTheory.SignedMeasure α)
    (μCoord : Fin n → Measure α)
    (hcoord :
      ∀ i : Fin n, ∀ s : Set α, MeasurableSet s → ENNReal.ofReal |sCoordSM i s| ≤ μCoord i s)
    (hμCoordFinite : ∀ i : Fin n, μCoord i Set.univ ≠ ⊤) :
    (totalVariation (n := n) (VectorMeasure.ofCoordSignedMeasures (n := n) sCoordSM)) Set.univ ≠ ⊤ := by
  classical
  set D : MeasureTheory.VectorMeasure α (Fin n → ℝ) :=
    VectorMeasure.ofCoordSignedMeasures (n := n) sCoordSM
  set μ : Measure α := totalVariation (n := n) D
  have huniv : MeasurableSet (Set.univ : Set α) := MeasurableSet.univ

  -- Bound `μ univ` by the finite coordinate sum.
  have hμ_le :
      μ Set.univ ≤ (Finset.univ.sum fun i : Fin n => μCoord i Set.univ) := by
    have hμ_apply : μ Set.univ = variationPre (n := n) D Set.univ := by
      simpa [μ] using (totalVariation_apply (n := n) D Set.univ huniv)
    -- `|D| univ` is a supremum over finite measurable partitions.
    rw [hμ_apply, variationPre_eq_iSup (n := n) D Set.univ]
    refine iSup_le ?_
    intro Q
    -- First bound each part's Euclidean norm by the sum of coordinate absolute values.
    have hsum1 :
        Q.P.parts.sum (fun t =>
            ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (D t i) ^ 2))) ≤
          Q.P.parts.sum (fun t => (Finset.univ.sum fun i : Fin n => ENNReal.ofReal |D t i|)) := by
      refine Finset.sum_le_sum ?_
      intro t ht
      simpa using (ennreal_ofReal_sqrt_sum_sq_le_sum_ofReal_abs (n := n) (fun i => D t i))
    -- Commute the finite sums.
    have hswap :
        Q.P.parts.sum (fun t => (Finset.univ.sum fun i : Fin n => ENNReal.ofReal |D t i|)) =
          Finset.univ.sum (fun i : Fin n => Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|)) := by
      classical
      simpa using
        (Finset.sum_comm (s := Q.P.parts) (t := (Finset.univ : Finset (Fin n)))
          (f := fun t i => ENNReal.ofReal |D t i|))
    -- For each coordinate, bound the part-sum by `μCoord i univ`.
    have hcoord_sum_le (i : Fin n) :
        Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|) ≤ μCoord i Set.univ := by
      have hle_part :
          ∀ t ∈ Q.P.parts, ENNReal.ofReal |D t i| ≤ μCoord i t := by
        intro t ht
        have ht_meas : MeasurableSet t := Q.measurable t ht
        have hDt : D t i = sCoordSM i t := by
          simp [D, VectorMeasure.ofCoordSignedMeasures_apply]
        simpa [hDt] using (hcoord i t ht_meas)
      have hsum_le :
          Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|) ≤ Q.P.parts.sum (fun t => μCoord i t) := by
        refine Finset.sum_le_sum ?_
        intro t ht
        exact hle_part t ht
      -- The measures of the parts of a finite partition of `univ` sum to `μCoord i univ`.
      have hsum_meas :
          Q.P.parts.sum (fun t => μCoord i t) = μCoord i Set.univ := by
        have hmeas : ∀ t ∈ Q.P.parts, MeasurableSet t := by
          intro t ht
          exact Q.measurable t ht
        simpa using (ForMathlib.Finpartition.measure_sum_parts_eq (μ := μCoord i) (s := (Set.univ : Set α))
          (P := Q.P) hmeas)
      exact hsum_le.trans_eq (by simp only [hsum_meas])
    calc
      Q.P.parts.sum (fun t =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (D t i) ^ 2)))
          ≤ Q.P.parts.sum (fun t => (Finset.univ.sum fun i : Fin n => ENNReal.ofReal |D t i|)) := hsum1
      _ = Finset.univ.sum (fun i : Fin n => Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|)) := hswap
      _ ≤ Finset.univ.sum (fun i : Fin n => μCoord i Set.univ) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            simpa using hcoord_sum_le i

  have hμSum_ne : (Finset.univ.sum fun i : Fin n => μCoord i Set.univ) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 ?_
    intro i hi
    exact hμCoordFinite i
  exact ne_top_of_le_ne_top hμSum_ne hμ_le

/-- If each coordinate signed measure satisfies `|s i t| ≤ μ i t` on measurable sets, then the
total variation of `ofCoordSignedMeasures s` satisfies `|D| s ≤ ∑ i, μ i s` on measurable `s`. -/
theorem totalVariation_apply_le_sum_coord
    (sCoordSM : Fin n → MeasureTheory.SignedMeasure α)
    (μCoord : Fin n → Measure α)
    (hcoord :
      ∀ i : Fin n, ∀ s : Set α, MeasurableSet s → ENNReal.ofReal |sCoordSM i s| ≤ μCoord i s)
    {s : Set α} (hs : MeasurableSet s) :
    (totalVariation (n := n) (VectorMeasure.ofCoordSignedMeasures (n := n) sCoordSM)) s ≤
      Finset.univ.sum (fun i : Fin n => μCoord i s) := by
  classical
  set D : MeasureTheory.VectorMeasure α (Fin n → ℝ) :=
    VectorMeasure.ofCoordSignedMeasures (n := n) sCoordSM
  have hμ_apply :
      totalVariation (n := n) D s = variationPre (n := n) D s := by
    simpa using (totalVariation_apply (n := n) D s hs)
  -- `|D| s` is a supremum over finite measurable partitions of `s`.
  rw [hμ_apply, variationPre_eq_iSup (n := n) D s]
  refine iSup_le ?_
  intro Q
  -- First bound each part's Euclidean norm by the sum of abs coordinates.
  have hsum1 :
      Q.P.parts.sum (fun t =>
          ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (D t i) ^ 2))) ≤
        Q.P.parts.sum (fun t => (Finset.univ.sum fun i : Fin n => ENNReal.ofReal |D t i|)) := by
    refine Finset.sum_le_sum ?_
    intro t ht
    simpa using (ennreal_ofReal_sqrt_sum_sq_le_sum_ofReal_abs (n := n) (fun i => D t i))
  -- Commute sums: `∑_t ∑_i = ∑_i ∑_t`.
  have hswap :
      Q.P.parts.sum (fun t => (Finset.univ.sum fun i : Fin n => ENNReal.ofReal |D t i|)) =
        Finset.univ.sum (fun i : Fin n => Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|)) := by
    classical
    simpa using
      (Finset.sum_comm (s := Q.P.parts) (t := (Finset.univ : Finset (Fin n)))
        (f := fun t i => ENNReal.ofReal |D t i|))
  -- For each coordinate, bound the part-sum by `μCoord i s`.
  have hcoord_sum_le (i : Fin n) :
      Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|) ≤ μCoord i s := by
    have hle_part :
        ∀ t ∈ Q.P.parts, ENNReal.ofReal |D t i| ≤ μCoord i t := by
      intro t ht
      have ht_meas : MeasurableSet t := Q.measurable t ht
      have hDt : D t i = sCoordSM i t := by
        simp [D, VectorMeasure.ofCoordSignedMeasures_apply]
      simpa [hDt] using (hcoord i t ht_meas)
    have hsum_le :
        Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|) ≤ Q.P.parts.sum (fun t => μCoord i t) := by
      refine Finset.sum_le_sum ?_
      intro t ht
      exact hle_part t ht
    have hsum_meas :
        Q.P.parts.sum (fun t => μCoord i t) = μCoord i s := by
      have hmeas : ∀ t ∈ Q.P.parts, MeasurableSet t := by
        intro t ht
        exact Q.measurable t ht
      simpa using (ForMathlib.Finpartition.measure_sum_parts_eq (μ := μCoord i) (s := s) (P := Q.P) hmeas)
    exact hsum_le.trans_eq (by simp only [hsum_meas])
  calc
    Q.P.parts.sum (fun t =>
        ENNReal.ofReal (Real.sqrt (∑ i : Fin n, (D t i) ^ 2)))
        ≤ Q.P.parts.sum (fun t => (Finset.univ.sum fun i : Fin n => ENNReal.ofReal |D t i|)) := hsum1
    _ = Finset.univ.sum (fun i : Fin n => Q.P.parts.sum (fun t => ENNReal.ofReal |D t i|)) := hswap
    _ ≤ Finset.univ.sum (fun i : Fin n => μCoord i s) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          simpa using hcoord_sum_le i

/-- If each coordinate signed measure has total variation at most `P`, then the total variation of
`ofCoordSignedMeasures s` is at most `n • P`. -/
theorem totalVariation_le_nsmul_of_coord_dom
    (sCoordSM : Fin n → MeasureTheory.SignedMeasure α)
    (P : Measure α)
    (hcoord_tv : ∀ i : Fin n, (sCoordSM i).totalVariation ≤ P) :
    (totalVariation (n := n) (VectorMeasure.ofCoordSignedMeasures (n := n) sCoordSM)) ≤
      (n : ENNReal) • P := by
  classical
  refine Measure.le_iff.2 ?_
  intro s hs
  have hle :
      (totalVariation (n := n) (VectorMeasure.ofCoordSignedMeasures (n := n) sCoordSM)) s ≤
        Finset.univ.sum (fun _i : Fin n => P s) := by
    simpa using
      (totalVariation_apply_le_sum_coord (n := n)
        (sCoordSM := sCoordSM) (μCoord := fun _ => P) (hcoord := fun i t ht => by
          have habs_le_tv :
              ENNReal.ofReal |(sCoordSM i) t| ≤ (sCoordSM i).totalVariation t := by
            simpa using (ForMathlib.SignedMeasure.ofReal_abs_apply_le_totalVariation (s := sCoordSM i) ht)
          exact habs_le_tv.trans (by simpa using (hcoord_tv i t)))
        (s := s) hs)
  have hsum_const :
      (Finset.univ.sum fun _i : Fin n => P s) = (n : ENNReal) * P s := by
    classical
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa [hsum_const, Measure.smul_apply, hs, mul_assoc] using hle

end VectorVariation

end

end Gaussian
