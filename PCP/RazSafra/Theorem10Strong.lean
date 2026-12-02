import PCP.RazSafra.Lemma4.DirectionDensity

/-!
# Raz–Safra Theorems 10, 9 and 8 for `d = 3`, via Lemma 4 at density `(2r+1)/|F|`

This file proves the `d = 3` cases of Theorems 10, 9 and 8 of Raz–Safra (RS97) without the
version of Lemma 4 at the paper's threshold `alphaPlus = (r+1)/|F|`, whose proof the paper
omits. The interpolation step uses instead Lemma 4 at density `(2r+1)/|F|`
(`rs97_lemma4_largePlaneSetClique_exists_of_density_twoR`, following Prahladh Harsha's TIFR
lecture notes). When `(2r+1)/|F|` is not below the large-clique cutoff `√alphaPlus` of Lemma 2,
then `√alphaPlus > 1/2` (`sqrt_alphaPlus_gt_half_of_densityTwoR_gt_sqrt_alphaPlus`), so the
consistency level `γ − 8√alphaPlus` in Theorem 10 is nonpositive and the conclusion holds
trivially.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- If `(2r+1)/|F| > √alphaPlus`, then `√alphaPlus > 1/2`. -/
lemma sqrt_alphaPlus_gt_half_of_densityTwoR_gt_sqrt_alphaPlus (r : ℕ)
    (h :
      ¬ RS97PlaneSet.densityTwoRThreshold (F := F) r ≤
        Real.sqrt (alphaPlus (F := F) r)) :
    (1 / 2 : ℝ) < Real.sqrt (alphaPlus (F := F) r) := by
  let q : ℝ := Fintype.card F
  let a : ℝ := (r + 1 : ℕ)
  let b : ℝ := (2 * r + 1 : ℕ)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card F)
  have ha_pos : 0 < a := by
    dsimp [a]
    exact_mod_cast (Nat.succ_pos r)
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    exact_mod_cast (Nat.zero_le (2 * r + 1))
  have hlt :
      Real.sqrt (alphaPlus (F := F) r) < b / q := by
    have h' := not_le.mp h
    simpa [RS97PlaneSet.densityTwoRThreshold, b, q] using h'
  have hα_nonneg : 0 ≤ alphaPlus (F := F) r :=
    alphaPlus_nonneg (F := F) r
  have hsq :
      alphaPlus (F := F) r < (b / q) ^ 2 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (alphaPlus (F := F) r) :=
      Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt hα_nonneg, hlt, hb_nonneg, hq_pos]
  have hα_eq : alphaPlus (F := F) r = a / q := by
    unfold alphaPlus
    dsimp [a, q]
    field_simp [ne_of_gt hq_pos]
    norm_num [Nat.add_comm]
  have haq_lt_bsq : a * q < b ^ 2 := by
    rw [hα_eq] at hsq
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    field_simp [hq_ne] at hsq
    nlinarith [hq_pos]
  have hb_sq_lt : b ^ 2 < 4 * a ^ 2 := by
    have hb_eq : b = 2 * (r : ℝ) + 1 := by
      simp [b]
    have ha_eq : a = (r : ℝ) + 1 := by
      simp [a]
    have hr_nonneg : 0 ≤ (r : ℝ) := by exact_mod_cast Nat.zero_le r
    rw [hb_eq, ha_eq]
    nlinarith
  have hq_lt : q < 4 * a := by
    nlinarith [ha_pos, haq_lt_bsq, hb_sq_lt]
  have hquarter_lt_alpha : (1 / 4 : ℝ) < alphaPlus (F := F) r := by
    rw [hα_eq]
    field_simp [ne_of_gt hq_pos]
    nlinarith [ha_pos, hq_lt]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (alphaPlus (F := F) r) :=
    Real.sqrt_nonneg _
  have hsquare :
      (1 / 2 : ℝ) ^ 2 < (Real.sqrt (alphaPlus (F := F) r)) ^ 2 := by
    rw [Real.sq_sqrt hα_nonneg]
    norm_num
    exact hquarter_lt_alpha
  nlinarith

/-- Every degree-`≤ r` table is globally consistent at any level `eta ≤ 0`. -/
theorem rs97PlaneSetGloballyConsistentAtLeast_of_eta_nonpos {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {eta : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (heta : eta ≤ 0) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T eta := by
  rcases rs97PlaneSetGloballyConsistentAtLeast_zero_of_degreeLE (F := F) hTdeg with
    ⟨A, hA, hzero⟩
  exact ⟨A, hA, heta.trans hzero⟩

/--
**RS97 Theorem 10, `d = 3`, explicit constant.**

If a degree-`≤ r` plane table `T` passes the plane-vs-plane test with probability at least
`gamma`, then `T` is globally consistent at level `gamma - 8·√alphaPlus`. The interpolation
step uses Lemma 4 at density `(2r+1)/|F|`
(`rs97_lemma4_largePlaneSetClique_exists_of_density_twoR`) instead of the
`alphaPlus` Lemma 4 statement.
-/
theorem rs97_theorem10_dim3_strong_explicit
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (gamma - 8 * Real.sqrt (alphaPlus (F := F) r)) := by
  classical
  by_cases hstrong :
      RS97PlaneSet.densityTwoRThreshold (F := F) r ≤
        Real.sqrt (alphaPlus (F := F) r)
  · let S := rs97PlaneSetIncidenceStructure (F := F) (d := 3)
    let agreeLine := rs97PlaneSetTaggedAgreeLine (F := F) (d := 3)
    let Ttab := rs97PlaneSetTaggedTable T
    have hβ_nonneg : 0 ≤ alphaPlus (F := F) r :=
      alphaPlus_nonneg (F := F) r
    have hpair :
        IsPairwiseConsistentAtLeast S agreeLine Ttab gamma := by
      simpa [S, agreeLine, Ttab] using
        isPairwiseConsistentAtLeast_rs97PlaneSetTagged_of_pairAcceptProb T hpw
    have hAT :
        PCP.Graph.AlmostTransitive
          (fun P Q : RS97PlaneSet F 3 =>
            P ≠ Q ∧ consistencyGraph S agreeLine Ttab P Q)
          (alphaPlus (F := F) r) := by
      simpa [S, agreeLine, Ttab,
        rs97PlaneSetTagged_consistencyGraph_eq_rs97PlaneSetGraphEdge] using
        hTdeg.almostTransitive_offDiag_rs97PlaneSetGraphEdge_le_alphaPlus
    have hinterp :
        ∀ (Y : Finset (RS97PlaneSet F 3)),
          Real.sqrt (alphaPlus (F := F) r) <
              (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) →
            (∀ P ∈ Y, ∀ Q ∈ Y, consistencyGraph S agreeLine Ttab P Q) →
            ∃ g : RS97Encoding F 3 r, ∀ P ∈ Y, P.restrictsTo T g := by
      intro Y hlarge hclique
      have hdense :
          RS97PlaneSet.densityTwoRThreshold (F := F) r <
            RS97PlaneSet.familyDensity (F := F) Y := by
        exact hstrong.trans_lt (by
          simpa [RS97PlaneSet.familyDensity] using hlarge)
      have hcliqueGraph :
          ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q := by
        intro P hP Q hQ
        have h := hclique P hP Q hQ
        simpa [S, agreeLine, Ttab,
          rs97PlaneSetTagged_consistencyGraph_eq_rs97PlaneSetGraphEdge] using h
      exact rs97_lemma4_largePlaneSetClique_exists_of_density_twoR
        Y T r hTdeg hcliqueGraph hdense
    have hdefault :
        ∀ P : RS97PlaneSet F 3, ∃ g : RS97Encoding F 3 r, P.restrictsTo T g := by
      intro P
      exact RS97PlaneSet.exists_restrictsTo hTdeg P
    have hall :
        IsGloballyConsistentAtLeast Ttab (RS97Encoding F 3 r)
          (fun P g => P.restrictsTo T g)
          (gamma - 6 * Real.sqrt (alphaPlus (F := F) r)) :=
      rs97_theorem10_of_almostTransitive_and_interpolation S agreeLine
        rs97PlaneSetTaggedAgreeLine_symm Ttab (RS97Encoding F 3 r)
        (fun P g => P.restrictsTo T g) hβ_nonneg hpair hAT hinterp hdefault
    refine rs97PlaneSetGloballyConsistentAtLeast_of_basic_globalConsistentAtLeast
      (d := 3) (r := r) hall ?_
    have hbad :=
      eventProb_RS97PlaneSet_not_intersectByLine_dim3_le_sqrt_alphaPlus (F := F) r
    have hsqrt_nonneg : 0 ≤ Real.sqrt (alphaPlus (F := F) r) :=
      Real.sqrt_nonneg _
    nlinarith
  · have hsqrt_half :
        (1 / 2 : ℝ) < Real.sqrt (alphaPlus (F := F) r) :=
      sqrt_alphaPlus_gt_half_of_densityTwoR_gt_sqrt_alphaPlus (F := F) r hstrong
    have hgamma_le_one : gamma ≤ 1 := by
      exact hpw.trans (conditionalEventProb_le_one
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
        (rs97PlaneSetPairAccepts T))
    have heta : gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤ 0 := by
      nlinarith
    exact rs97PlaneSetGloballyConsistentAtLeast_of_eta_nonpos
      (F := F) hTdeg heta

/--
**RS97 Theorem 10, `d = 3`.**

There is a constant `C > 0` such that every degree-`≤ r` table accepted with probability at
least `gamma` is globally consistent at level `gamma - C·√alphaPlus`
(`rs97_theorem10_dim3_strong_explicit` with `C = 8`).
-/
theorem rs97_theorem10_dim3_strong :
    ∃ C : ℝ,
      0 < C ∧
      ∀ (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) {gamma : ℝ},
        RS97PlaneSetTableDegreeLE T r →
        gamma ≤ rs97PlaneSetPairAcceptProb T →
        rs97PlaneSetGloballyConsistentAtLeast (r := r) T
          (gamma - C * Real.sqrt (alphaPlus (F := F) r)) := by
  refine ⟨8, by norm_num, ?_⟩
  intro T r gamma hTdeg hpw
  exact rs97_theorem10_dim3_strong_explicit T r hTdeg hpw

/--
The reduction of Theorem 9 to the small-label term, for `d = 3`: there is a constant `C > 0`
such that every degree-`≤ r` table has a labeling `A` by restricting encodings with
impermissible acceptance probability at most `C·√alphaPlus` plus the small-label pair
probability of `A`.
-/
theorem rs97_theorem9_dim3_reduction_to_smallLabelPairs_strong :
    ∃ C : ℝ,
      0 < C ∧
      ∀ (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) (delta : ℝ),
        RS97PlaneSetTableDegreeLE T r →
        ∃ A : RS97PlaneSet F 3 → RS97Encoding F 3 r,
          (∀ P : RS97PlaneSet F 3, P.restrictsTo T (A P)) ∧
          rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
            C * Real.sqrt (alphaPlus (F := F) r) +
              rs97PlaneSetExtensionSmallLabelPairProb T delta A := by
  rcases rs97_theorem10_dim3_strong (F := F) with ⟨C, hC, h10⟩
  refine ⟨C, hC, ?_⟩
  intro T r delta hTdeg
  exact exists_rs97PlaneSetImpermissibleAcceptProb_le_globalGap_add_smallLabel
    (delta := delta) (epsilon := C * Real.sqrt (alphaPlus (F := F) r))
    (h10 T r hTdeg le_rfl)

/--
**RS97 Theorem 9, `d = 3`, explicit constants.**

For a degree-`≤ r` table and `0 ≤ delta`, the impermissible acceptance probability is at most
`10·(3·alphaPlus^(1/2) + delta)`. It follows from Theorem 10 with constant `8` and the
`d = 3` small-label estimate `rs97_smallLabelPairProb_dim3_le_two_delta`.
-/
theorem rs97_theorem9_dim3_strong_explicit
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) {delta : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (hdelta : 0 ≤ delta) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
      10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) := by
  have hglobal :
      rs97PlaneSetGloballyConsistentAtLeast (r := r) T
        (rs97PlaneSetPairAcceptProb T - 8 * Real.sqrt (alphaPlus (F := F) r)) :=
    rs97_theorem10_dim3_strong_explicit T r hTdeg le_rfl
  rcases exists_rs97PlaneSetImpermissibleAcceptProb_le_globalGap_add_smallLabel
      (delta := delta) (epsilon := 8 * Real.sqrt (alphaPlus (F := F) r)) hglobal with
    ⟨A, hA, himp⟩
  have hsmall := rs97_smallLabelPairProb_dim3_le_two_delta T A hA hdelta
  have hsqrt :
      Real.sqrt (alphaPlus (F := F) r) =
        Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_eq_pow]
  have hx_nonneg : 0 ≤ Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) :=
    Real.rpow_nonneg (alphaPlus_nonneg (F := F) r) _
  have hnum :
      8 * Real.sqrt (alphaPlus (F := F) r) + 2 * delta ≤
        10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) := by
    rw [hsqrt]
    nlinarith [hdelta, hx_nonneg]
  calc
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta
        ≤ 8 * Real.sqrt (alphaPlus (F := F) r) +
            rs97PlaneSetExtensionSmallLabelPairProb T delta A := himp
    _ ≤ 8 * Real.sqrt (alphaPlus (F := F) r) + 2 * delta := by
      nlinarith
    _ ≤ 10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) := hnum

/--
**RS97 Theorem 9, `d = 3`.**

There are constants `C > 0` and `c ≥ 2` with impermissible acceptance probability at most
`C·(3·alphaPlus^(1/c) + delta)` for every degree-`≤ r` table and `0 ≤ delta` (here `C = 10`,
`c = 2`). The proof does not use Lemma 4 at the paper's threshold.
-/
theorem rs97_theorem9_dim3_strong :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) {delta : ℝ},
        RS97PlaneSetTableDegreeLE T r →
        0 ≤ delta →
        rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
          C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro T r delta hTdeg hdelta
  exact rs97_theorem9_dim3_strong_explicit T r hTdeg hdelta

/--
**RS97 Theorem 8, `d = 3`, explicit constants.**

If `20·3·alphaPlus^(1/2) < gamma` and a degree-`≤ r` table passes the test with probability
greater than `gamma`, then some degree-`≤ r` encoding agrees with the table on at least a
`gamma / 20` fraction of the planes.
-/
theorem rs97_theorem8_dim3_strong_explicit
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) (gamma : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hthreshold :
      20 * 3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) < gamma)
    (haccept : gamma < rs97PlaneSetPairAcceptProb T) :
    ∃ g : RS97Encoding F 3 r,
      gamma / 20 ≤ rs97PlaneSetEncodingSupportFraction T g := by
  have hbase :
      ∃ g : RS97Encoding F 3 r,
        gamma / (2 * 10) ≤ rs97PlaneSetEncodingSupportFraction T g := by
    refine exists_rs97PlaneSetEncodingSupportFraction_ge_of_accept_gt_impermissible_bound
      (T := T) (r := r) (C := 10)
      (B := 3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)))
      (by norm_num) ?_ ?_ ?_ haccept
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (alphaPlus_nonneg (F := F) r) _)
    · intro delta hdelta
      exact rs97_theorem9_dim3_strong_explicit T r hTdeg hdelta
    · nlinarith [hthreshold]
  rcases hbase with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  have hden : (2 : ℝ) * 10 = 20 := by norm_num
  rw [hden] at hg
  exact hg

/--
**RS97 Theorem 8, `d = 3`.**

There are constants `C > 0` and `c ≥ 2` such that, if a degree-`≤ r` table passes the
plane-vs-plane test with probability `> gamma > C·3·alphaPlus^(1/c)`, some degree-`≤ r` encoding
agrees with the table on at least a `gamma / C` fraction of the planes.
-/
theorem rs97_theorem8_dim3_strong :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) (gamma : ℝ),
        RS97PlaneSetTableDegreeLE T r →
        C * 3 * Real.rpow (alphaPlus (F := F) r) (1 / c) < gamma →
        gamma < rs97PlaneSetPairAcceptProb T →
        ∃ g : RS97Encoding F 3 r,
          gamma / C ≤ rs97PlaneSetEncodingSupportFraction T g := by
  refine ⟨20, 2, by norm_num, by norm_num, ?_⟩
  intro T r gamma hTdeg hthreshold haccept
  exact rs97_theorem8_dim3_strong_explicit T r gamma hTdeg hthreshold haccept

end

end
end PCP.RazSafra
