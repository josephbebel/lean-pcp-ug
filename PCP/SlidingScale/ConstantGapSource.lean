import PCP.SlidingScale.Incidence.Projection
import PCP.MRTwoQuery.Theorem67Prerequisites

/-!
# A constant-gap 3SAT projection source for Table 1, row 2

This file proves `table1_row2_constantGapSource`: Dinur's gap amplification applied to 3SAT
(the seed of Lemma 8.3 of *The PCP theorem by gap amplification* followed by `O(log log n)`
amplification rounds, `PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_tail_constantGap`),
then degree reduction over a family of edge expanders, then the incidence test, give one
constant-gap projection Label-Cover family with fixed alphabets, fixed degrees and polynomial
size.  The size bound counts both vertex sides and all incidence edges, not only proof
positions.
-/

namespace PCP.SlidingScale

open PCP.Dinur PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.RoutedPrep1
open PCP.MRTwoQuery

noncomputable section

/-- The graph-size bound of Dinur's Lemma 8.3 seed followed by its amplification rounds,
`B ^ (pGap * (⌊log₂ (⌊log₂ n⌋ + 2)⌋ + 1) + 1) * (n * (⌊log₂ n⌋ + 2) ^ pSize)`, is at most
`n ^ p` for one exponent `p > 0` and every `n ≥ 2`. -/
theorem row2_tailSizeBudget_polynomial (B : ℝ) (pSize pGap : ℕ) (hB : 1 ≤ B) :
    ∃ p : ℝ, 0 < p ∧ ∀ n : ℕ, 2 ≤ n →
      B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
          ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize) ≤ (n : ℝ) ^ p := by
  obtain ⟨C, hC, hbound⟩ := theorem6_tailSizeBudget_le B pSize pGap hB
  refine ⟨1 + 2 * C, by positivity, ?_⟩
  intro n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : (1 : ℝ) ≤ PCP.logInputSize n := by
    rw [theorem6_logInputSize_eq_logb hn]
    calc (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hL : theorem7LogLogScale n ≤ 2 * PCP.logInputSize n := by
    unfold theorem7LogLogScale
    have h := Real.log_le_sub_one_of_pos
      (by linarith : 0 < PCP.logInputSize n + 2)
    linarith
  have hexp : C * theorem7LogLogScale n ≤ 2 * C * PCP.logInputSize n := by
    nlinarith
  calc
    _ ≤ (n : ℝ) * (2 : ℝ) ^ (C * theorem7LogLogScale n) := hbound n hn
    _ ≤ (n : ℝ) * (2 : ℝ) ^ (2 * C * PCP.logInputSize n) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hnpos.le
    _ = (n : ℝ) ^ (1 + 2 * C) := by
      rw [theorem6_logInputSize_eq_logb hn, mul_comm (2 * C),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hnpos,
        Real.rpow_add hnpos, Real.rpow_one]

/-- A fixed-alphabet, fixed-degree projection Label-Cover source for 3SAT (Table 1, row 2).

There are constants `0 < δ ≤ 1`, `K, p > 0` and `d > 0`, chosen before the input size and the
formula, such that every 3SAT formula `φ` of size `n` maps to a constraint graph `G` over
`Fin 8` whose incidence projection game is left-regular of degree 2 and right-regular of
degree `d`, is completely satisfiable when `φ` is satisfiable, has value at most `1 - δ`
when it is not, and for `n ≥ 2` has size (vertices plus three times the edges) at most
`K n^p`.  The incidence game has alphabets of cardinalities 64 and 8.
-/
theorem table1_row2_constantGapSource :
    ∃ (delta K p : ℝ) (d : ℕ),
      0 < delta ∧ delta ≤ 1 ∧ 0 < K ∧ 0 < p ∧ 0 < d ∧
      ∀ (n : ℕ) (phi : PCP.SizedThreeSAT n),
        ∃ (m : ℕ) (G : ConstraintGraph (Fin m) (Fin 8)) (hE : 0 < G.numEdges),
          0 < m ∧
          (incidenceProjection G hE).LeftRegular 2 ∧
          (incidenceProjection G hE).RightRegular d ∧
          (PCP.sizedThreeSATSatisfiable phi →
            (incidenceProjection G hE).CompletelySatisfiable) ∧
          (¬ PCP.sizedThreeSATSatisfiable phi →
            (incidenceProjection G hE).ValueAtMost (1 - delta)) ∧
          (2 ≤ n → ((m + 3 * G.numEdges : ℕ) : ℝ) ≤ K * (n : ℝ) ^ p) := by
  classical
  obtain ⟨E⟩ := exists_edgeExpanderSupply (Fin 8)
  obtain ⟨gamma, B, pSize, pGap, hgamma, hgamma1, hB, _, _, hsource⟩ :=
    combpcpLemma83_tail_constantGap
  obtain ⟨p, hp, hpoly⟩ := row2_tailSizeBudget_polynomial B pSize pGap hB
  let a : ℝ := 1 / (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by positivity)]
    have hd : (1 : ℝ) ≤ ((E.d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ E.d + 1)
    have hK : (1 : ℝ) ≤ (edgeExpanderSupplyK E : ℝ) + 1 := by
      have hnonneg : (0 : ℝ) ≤ edgeExpanderSupplyK E := Nat.cast_nonneg _
      linarith
    nlinarith
  refine ⟨a * gamma / 2, 3 * ((E.d + 3 : ℕ) : ℝ), p, E.d + 1,
    by positivity, ?_, by positivity, hp, by omega, ?_⟩
  · have hprod := mul_le_mul ha1 hgamma1 hgamma.le (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  intro n phi
  obtain ⟨st, hsat, hgap, hsize⟩ := hsource n phi
  let m := Fintype.card (RoutedPrep1.CloudVertex st.graph)
  let G := prep1ToFinOfSupply E st.graph
  have hGE : 0 < G.numEdges := by
    dsimp [G, prep1ToFinOfSupply, Expanders.ZigZag.ConstraintGraph.toFin]
    rw [numEdges_mapVertices]
    exact prep1OfSupply_numEdges_pos E st.graph st.numEdges_pos
  have hm : 0 < m := by
    dsimp [m]
    rw [RoutedPrep1.card_cloudVertex]
    exact Nat.mul_pos (by decide) st.numEdges_pos
  refine ⟨m, G, hGE, hm, incidenceProjection_leftRegular G hGE,
    incidenceProjection_rightRegular G hGE (prep1ToFinOfSupply_isRegular E st.graph),
    ?_, ?_, ?_⟩
  · intro hphi
    apply incidenceProjection_completeness G hGE
    apply (UNSAT_eq_zero_iff_satisfiable G).mp
    rw [show G = prep1ToFinOfSupply E st.graph from rfl, prep1ToFinOfSupply_UNSAT]
    exact prep1_completeness st.graph (cloudEdgesOfSupply E st.graph)
      ((UNSAT_eq_zero_iff_satisfiable st.graph).mpr (hsat.mpr hphi))
  · intro hphi L
    have hregGap := prep1ToFinOfSupply_soundness E st.graph
    rw [prep1ToFinSoundnessFactor_eq E st.graph st.numEdges_pos] at hregGap
    have hscaled : a * gamma ≤ G.UNSAT :=
      (mul_le_mul_of_nonneg_left (hgap hphi) ha.le).trans hregGap
    have hinc := incidenceProjection_soundness G hGE L
    linarith
  · intro hn
    have hgraphSize := prep1ToFinOfSupply_size_le_source E st.graph
    have hbase : st.rsize ≤ (n : ℝ) ^ p := hsize.trans (hpoly n hn)
    have hcount : m + 3 * G.numEdges ≤ 3 * G.size := by
      simp only [ConstraintGraph.size, Fintype.card_fin, ConstraintGraph.numEdges]
      omega
    have hcountR : ((m + 3 * G.numEdges : ℕ) : ℝ) ≤ 3 * (G.size : ℝ) := by
      exact_mod_cast hcount
    have hsizeG : (G.size : ℝ) ≤ ((E.d + 3 : ℕ) : ℝ) * (n : ℝ) ^ p :=
      hgraphSize.trans (mul_le_mul_of_nonneg_left hbase (by positivity))
    nlinarith

end

end PCP.SlidingScale
