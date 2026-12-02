import UniqueGames.BKS.GrassmannTest.IntervalDensity
import UniqueGames.BKS.GrassmannTest.FixedFlagAveraging

/-!
# Transporting a shortcode decoder into a Grassmann interval

This is the density comparison applied to the decoder produced by the shortcode soundness argument
of Barak–Kothari–Steurer (BKS).  A nonempty nice set is exactly the graph-chart part of its
transported Grassmann interval.  The chart occupies at least one quarter of that interval, so
agreement with the affine matrix decoder gives agreement with the corresponding ambient linear
functional on at least one quarter of the decoder density
(`quarter_mul_decoderDensity_le_intervalAgreement`).  Choosing a flag `Q ≤ W` inside the
interval turns this into a zoom-in/zoom-out statement (`exists_fixedFlag_affineDecoder`).
-/

noncomputable section

namespace UniqueGames.BKS
open Probability

open ConstantRegime Grassmann.Pseudorandom DKKMS

open Boolean Grassmann
open Classical in
/-- **Decoder density in a Grassmann interval.**  For a nonempty nice set `T`, a quarter of the
density of `T` on which the chart labeling agrees with the affine decoder `M ↦ M z + u` is at most
the fraction of the Grassmann interval `grSlice ell A B` of `T` on which `F` agrees with the
restriction of the ambient functional `(x, y) ↦ ⟪x, u⟫ + ⟪y, z⟫`. -/
theorem quarter_mul_decoderDensity_le_intervalAgreement
    {ell m : ℕ} (T : NiceSet ell m) (hT : Nonempty T.Carrier)
    (F : Assignment ell (ChartAmbient ell m))
    (z : Fin m → F2) (u : Fin ell → F2) :
    (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
      Probability.avgOn
        (grSlice ell (leftConstraintSpan T.left)
          (rightConstraintKernel T.right))
        (fun L => if F L =
            globalRes (rightConstraintFunctional z u)
              (L : Submodule F2 (ChartAmbient ell m))
          then (1 : ℝ) else 0) := by
  let A := leftConstraintSpan T.left
  let B := rightConstraintKernel T.right
  let S := grSlice ell A B
  let good : GrVertex ell (ChartAmbient ell m) → ℝ := fun L =>
    if F L = globalRes (rightConstraintFunctional z u)
        L.1 then 1 else 0
  let C := S.filter FullProjection
  let e : T.Carrier ≃ {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} :=
    { toFun := fun M => ⟨graphVertex M.1, by
        have hM := (NiceSet.Holds_iff T M.1).mp M.2
        exact Finset.mem_filter.2 ⟨
          mem_grSlice.2 ⟨hM.2, hM.1⟩,
          fullProjection_graphVertex M.1⟩⟩
      invFun := fun L => ⟨chartMatrix (Finset.mem_filter.1 L.2).2, by
        rw [NiceSet.Holds_chartMatrix_iff (Finset.mem_filter.1 L.2).2 T]
        exact ⟨(mem_grSlice.1 (Finset.mem_filter.1 L.2).1).2,
          (mem_grSlice.1 (Finset.mem_filter.1 L.2).1).1⟩⟩
      left_inv := fun M => by
        apply Subtype.ext
        exact graphVertex_injective
          (graphVertex_chartMatrix (fullProjection_graphVertex M.1))
      right_inv := fun L => by
        apply Subtype.ext
        exact graphVertex_chartMatrix (Finset.mem_filter.1 L.2).2 }
  have hCne : C.Nonempty := by
    let M : T.Carrier := Classical.choice hT
    exact ⟨(e M).1, (e M).2⟩
  have hSne : S.Nonempty := by
    obtain ⟨L, hLC⟩ := hCne
    exact ⟨L, (Finset.mem_filter.1 hLC).1⟩
  have hCcard : C.card ≠ 0 := Finset.card_ne_zero.2 hCne
  have hScard : S.card ≠ 0 := Finset.card_ne_zero.2 hSne
  let : Nonempty {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} :=
    ⟨⟨hCne.choose, hCne.choose_spec⟩⟩
  have hdecoder : decoderDensity T (chartLabeling F) z u =
      Probability.avg (fun L : {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} =>
        good L.1) := by
    unfold decoderDensity
    rw [← Probability.avg_equiv e (fun L :
      {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} => good L.1)]
    apply Probability.avg_eq_of_const
    intro M
    have heval : (e M).1 = graphVertex M.1 := rfl
    rw [heval]
    unfold good
    have hres : globalRes (rightConstraintFunctional z u) (graphSubmodule M.1) =
        globalRes (rightConstraintFunctional z u)
          ((graphVertex M.1 : GrVertex ell (ChartAmbient ell m)) :
            Submodule F2 (ChartAmbient ell m)) := rfl
    by_cases hM : chartLabeling F M.1 = affine z u M.1
    · have hM' := (chartLabeling_eq_affine_iff_globalRes F z u M.1).mp hM
      rw [ite_eq_left hM, ite_eq_left (hM'.trans hres)]
    · have hM' : F (graphVertex M.1) ≠
          globalRes (rightConstraintFunctional z u) (graphSubmodule M.1) :=
        fun h => hM ((chartLabeling_eq_affine_iff_globalRes F z u M.1).mpr h)
      have hM'' : F (graphVertex M.1) ≠
          globalRes (rightConstraintFunctional z u)
            ((graphVertex M.1 : GrVertex ell (ChartAmbient ell m)) :
              Submodule F2 (ChartAmbient ell m)) :=
        fun h => hM' (h.trans hres.symm)
      rw [ite_eq_right hM, ite_eq_right hM'']
  have hchart : (1 : ℝ) / 4 ≤ (C.card : ℝ) / (S.card : ℝ) := by
    let M : T.Carrier := Classical.choice hT
    have hM := (NiceSet.Holds_iff T M.1).mp M.2
    have h := quarter_le_avgOn_fullProjection_grSlice
      (M := M.1) hM.2 hM.1
    rw [avgOn_eq_sum_div hScard] at h
    simpa only [S, C, Finset.sum_boole] using h
  have hgoodNonneg : 0 ≤ Probability.avg
      (fun L : {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} => good L.1) := by
    apply Probability.avg_nonneg
    intro L
    simp only [good]
    split <;> norm_num
  have hfactor : (C.card : ℝ) / (S.card : ℝ) *
        Probability.avg
          (fun L : {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} => good L.1) =
      Probability.avgOn S (fun L => if FullProjection L then good L else 0) := by
    have hsum : ∑ L ∈ S, (if FullProjection L then good L else 0) =
        ∑ L ∈ C, good L := by
      simp only [C, Finset.sum_filter]
    rw [avgOn_eq_sum_div hScard, hsum]
    unfold Probability.avg
    rw [Finset.sum_coe_sort, Fintype.card_coe]
    field_simp
  have hmasked : Probability.avgOn S (fun L => if FullProjection L then good L else 0) ≤
      Probability.avgOn S good := by
    rw [avgOn_eq_sum_div hScard, avgOn_eq_sum_div hScard]
    apply div_le_div_of_nonneg_right
    · apply Finset.sum_le_sum
      intro L hLS
      by_cases hfull : FullProjection L
      · rw [ite_eq_left hfull]
      · rw [ite_eq_right hfull]
        have hgoodL : 0 ≤ good L := by
          change 0 ≤ (if F L =
              globalRes (rightConstraintFunctional z u)
                L.1
            then (1 : ℝ) else 0)
          split <;> norm_num
        exact hgoodL
    · positivity
  change (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
    Probability.avgOn S good
  rw [hdecoder]
  calc
    (1 : ℝ) / 4 * Probability.avg
        (fun L : {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} => good L.1) ≤
        (C.card : ℝ) / (S.card : ℝ) * Probability.avg
          (fun L : {L : GrVertex ell (ChartAmbient ell m) // L ∈ C} => good L.1) :=
      mul_le_mul_of_nonneg_right hchart hgoodNonneg
    _ = Probability.avgOn S (fun L => if FullProjection L then good L else 0) := hfactor
    _ ≤ Probability.avgOn S good := hmasked

open Boolean Grassmann
open Classical in
/-- **Fixed-flag decoder.**  If `T` is a nonempty nice set of complexity at most `R`, with
`R ≤ ell` and `R ≤ m`, there are subspaces `Q ≤ W` with `dim Q = R` and `dim W = ell + m - R` such
that the agreement of `F` on the zoom-in of `Q` and zoom-out of `W` with the restriction of the
ambient functional is at least a quarter of the decoder density. -/
theorem exists_fixedFlag_affineDecoder
    {ell m R : ℕ} (T : NiceSet ell m) (hT : Nonempty T.Carrier)
    (hTR : T.complexity ≤ R) (hRell : R ≤ ell) (hRm : R ≤ m)
    (F : Assignment ell (ChartAmbient ell m))
    (z : Fin m → F2) (u : Fin ell → F2) :
    ∃ Q W : Submodule F2 (ChartAmbient ell m),
      Q ≤ W ∧ Module.finrank F2 Q = R ∧
        Module.finrank F2 W = ell + m - R ∧
          (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
            agrWith F Q
              ⟨W, globalRes (rightConstraintFunctional z u) W⟩ := by
  let A := leftConstraintSpan T.left
  let B := rightConstraintKernel T.right
  let g := rightConstraintFunctional z u
  let good : GrVertex ell (ChartAmbient ell m) → ℝ := fun L =>
    if F L = globalRes g (L : Submodule F2 (ChartAmbient ell m)) then 1 else 0
  let M : T.Carrier := Classical.choice hT
  have hM := (NiceSet.Holds_iff T M.1).mp M.2
  have hAB : A ≤ B := hM.2.trans hM.1
  have hleft : Module.finrank F2 A ≤ T.left.length :=
    finrank_leftConstraintSpan_le T.left
  have hright : submoduleCodim B ≤ T.right.length :=
    submoduleCodim_rightConstraintKernel_le T.right
  have hcomplex : Module.finrank F2 A + submoduleCodim B ≤ R := by
    unfold NiceSet.complexity at hTR
    omega
  have hdim : Module.finrank F2 (ChartAmbient ell m) = ell + m := by
    simp [ChartAmbient]
  have hinterval :
      (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
        Probability.avgOn (grSlice ell A B) good := by
    exact quarter_mul_decoderDensity_le_intervalAgreement T hT F z u
  obtain ⟨Q, W, hQW, hQ, hW, havg⟩ :=
    exists_fixedFlag_avgOn_ge_of_complexity_le
      (n := ell + m) (R := R) hdim hAB hcomplex hRell (by omega) good
  refine ⟨Q, W, hQW, hQ, hW, ?_⟩
  calc
    (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
        Probability.avgOn (grSlice ell A B) good := hinterval
    _ ≤ Probability.avgOn (zoom ell Q W) good := havg
    _ = agrWith F Q ⟨W, globalRes g W⟩ := by
      unfold agrWith
      apply avgOn_congr
      intro L hL
      have hLW := (mem_zoom.1 hL).2
      dsimp only [good]
      rw [agreesWith, dite_eq_left hLW, resLE_globalRes]
      by_cases hEq : F L = globalRes g (L : Submodule F2 (ChartAmbient ell m))
      · simp [hEq]
      · simp [hEq]

end UniqueGames.BKS
