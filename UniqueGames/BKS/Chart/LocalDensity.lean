import UniqueGames.BKS.Chart.Expansion
import UniqueGames.BKS.Chart.NiceSets
import Grassmann.Graph.PseudorandomSet
import Grassmann.Pseudorandom.Theorem18

/-!
# Grassmann local density gives shortcode nice-set density

This file proves the density half of Lemma 3.7 of Barak–Kothari–Steurer (BKS), *Small-set
expansion in shortcode graph and the 2-to-2 conjecture*.  A Grassmann interval can contain
vertices outside the full-projection chart, so its denominator can only be larger than the
denominator of the associated matrix nice set, while the chart-image numerator is unchanged.
Consequently the Grassmann local density is a lower bound for the BKS nice-set density
(`grLocalDensity_chartImage_le_densityOnNice`).

The last section combines this with Lemma 3.5 of BKS
(`grExpansion_chartImage_le_of_internalRetention`) and Theorem 1.8 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(`Grassmann.Pseudorandom.theorem18`), to prove the BKS Inverse Shortcode Hypothesis
(`grassmannTheorem18_implies_inverseShortcode`).
-/

noncomputable section

namespace UniqueGames.BKS

open Grassmann.Pseudorandom
open scoped Matrix

open Boolean Grassmann
open Classical in
/-- The matrices whose graph subspaces belong to the interval `A ≤ L ≤ B`. -/
def intervalMatrices {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) : Finset (Mat ell m) :=
  Finset.univ.filter fun M =>
    A ≤ graphSubmodule M ∧ graphSubmodule M ≤ B

@[simp] theorem mem_intervalMatrices {ell m : ℕ}
    {A B : Submodule F2 (ChartAmbient ell m)} {M : Mat ell m} :
    M ∈ intervalMatrices A B ↔
      A ≤ graphSubmodule M ∧ graphSubmodule M ≤ B := by
  classical
  simp [intervalMatrices]

/-- Nice-set density for an interval is the literal finite density among the
matrices in that interval. -/
theorem densityOnNice_niceSetOfInterval_eq {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) (S : Finset (Mat ell m)) :
    densityOnNice (niceSetOfInterval A B) S =
      ((S ∩ intervalMatrices A B).card : ℝ) /
        (intervalMatrices A B).card := by
  classical
  unfold densityOnNice Probability.avg
  rw [Finset.sum_boole]
  have himage :
      (Finset.univ.filter fun M : (niceSetOfInterval A B).Carrier =>
          M.1 ∈ S).image Subtype.val =
        S ∩ intervalMatrices A B := by
    ext M
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, mem_intervalMatrices]
    constructor
    · rintro ⟨N, hNS, rfl⟩
      exact ⟨hNS, (NiceSet.Holds_niceSetOfInterval_iff A B N.1).mp N.2⟩
    · rintro ⟨hMS, hMAB⟩
      let N : (niceSetOfInterval A B).Carrier :=
        ⟨M, (NiceSet.Holds_niceSetOfInterval_iff A B M).mpr hMAB⟩
      exact ⟨N, hMS, rfl⟩
  have hnum :
      (Finset.univ.filter fun M : (niceSetOfInterval A B).Carrier =>
          M.1 ∈ S).card =
        (S ∩ intervalMatrices A B).card := by
    rw [← himage]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  have hden :
      Fintype.card (niceSetOfInterval A B).Carrier =
        (intervalMatrices A B).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext M
    simp [NiceSet.Holds_niceSetOfInterval_iff, intervalMatrices]
  rw [hnum, hden]

/-- Intersecting a chart image with a Grassmann interval is the chart image of
the corresponding matrix intersection. -/
theorem chartImage_inter_grSlice {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) (S : Finset (Mat ell m)) :
    chartImage S ∩ grSlice ell A B =
      chartImage (S ∩ intervalMatrices A B) := by
  classical
  ext L
  simp only [Finset.mem_inter, chartImage, Finset.mem_image,
    Grassmann.mem_grSlice, mem_intervalMatrices]
  constructor
  · rintro ⟨⟨M, hMS, rfl⟩, hMAB⟩
    exact ⟨M, ⟨hMS, hMAB⟩, rfl⟩
  · rintro ⟨M, ⟨hMS, hMAB⟩, rfl⟩
    exact ⟨⟨M, hMS, rfl⟩, hMAB⟩

/-- Only full-projection interval vertices come from matrices, so the matrix
interval has cardinality at most the full Grassmann interval. -/
theorem card_intervalMatrices_le_grSlice {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) :
    (intervalMatrices A B).card ≤ (grSlice ell A B).card := by
  calc
    (intervalMatrices A B).card =
        (chartImage (intervalMatrices A B)).card :=
      (card_chartImage _).symm
    _ ≤ (grSlice ell A B).card := by
      apply Finset.card_le_card
      intro L hL
      rcases Finset.mem_image.1 hL with ⟨M, hM, rfl⟩
      exact _root_.Grassmann.mem_grSlice.mpr
        (mem_intervalMatrices.mp hM)

/-- **Density direction of BKS Lemma 3.7.**  The local density of the chart image of `S` in the
Grassmann interval `A ≤ L ≤ B` is at most the density of `S` in the associated shortcode nice set
`niceSetOfInterval A B`. -/
theorem grLocalDensity_chartImage_le_densityOnNice {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) (S : Finset (Mat ell m)) :
    grLocalDensity (chartImage S) A B ≤
      densityOnNice (niceSetOfInterval A B) S := by
  rw [densityOnNice_niceSetOfInterval_eq, grLocalDensity,
    chartImage_inter_grSlice, card_chartImage]
  by_cases hI : (intervalMatrices A B).Nonempty
  · apply div_le_div_of_nonneg_left
    · positivity
    · exact_mod_cast Finset.card_pos.mpr hI
    · exact_mod_cast card_intervalMatrices_le_grSlice A B
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

/-! ## Theorem 1.8 implies the inverse shortcode hypothesis -/

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Binary exponential reciprocals eventually lie below every positive real
threshold. -/
theorem exists_one_div_two_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / (2 : ℝ) ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, (one_div_le_one_div_of_le (by positivity) ?_).trans_lt hn⟩
  exact_mod_cast succ_le_two_pow n

theorem one_div_two_pow_mono {a b : ℕ} (hab : a ≤ b) :
    1 / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ a := by
  apply one_div_le_one_div_of_le
  · positivity
  · exact pow_le_pow_right₀ (by norm_num) hab

/-- Positive nice-set density forces the carrier `T.Carrier` to be nonempty. -/
theorem nonempty_carrier_of_densityOnNice_pos {ell m : ℕ}
    (T : NiceSet ell m) (S : Finset (Mat ell m))
    (h : 0 < densityOnNice T S) : Nonempty T.Carrier := by
  by_contra hne
  let _ : IsEmpty T.Carrier := not_nonempty_iff.mp hne
  have hzero : densityOnNice T S = 0 := by
    unfold densityOnNice Probability.avg
    simp
  linarith

/-- **The BKS Inverse Shortcode Hypothesis follows from Theorem 1.8 of Khot–Minzer–Safra.**

The quantifiers are those of the paper's hypothesis: first `ell` is large, then the ambient
excess `m` is sufficiently large depending on `ell`. -/
theorem grassmannTheorem18_implies_inverseShortcode :
    InverseShortcodeHypothesis := by
  intro η hη
  by_cases hη1 : η ≤ 1
  · have hα0 : 0 < 1 - η / 4 := by linarith
    have hα1 : 1 - η / 4 < 1 := by linarith
    obtain ⟨eps, r, heps, ell0, hlarge⟩ :=
      Grassmann.Pseudorandom.theorem18 hα0 hα1
    obtain ⟨N, hN⟩ := exists_one_div_two_pow_lt (by positivity : 0 < η / 4)
    let ellStart := max ell0 (max N 1)
    refine ⟨eps, heps, r, ellStart, ?_⟩
    intro ell hellStart
    dsimp [ellStart] at hellStart
    have hell0 : ell0 ≤ ell := by omega
    have hNell : N ≤ ell := by omega
    have hellPos : 0 < ell := by omega
    obtain ⟨m0, hmLarge⟩ := hlarge ell hell0
    let mStart := max m0 (max N 1)
    refine ⟨mStart, ?_⟩
    intro m hmStart
    dsimp [mStart] at hmStart
    have hm0 : m0 ≤ m := by omega
    have hNm : N ≤ m := by omega
    have hmPos : 0 < m := by omega
    intro S hSne hret
    have hdeg : shortcodeDegenerateRate ell m ≤ η / 2 := by
      have hbound := shortcodeDegenerateRate_le ell m
      have hellSmall : 1 / (2 : ℝ) ^ ell < η / 4 :=
        (one_div_two_pow_mono hNell).trans_lt hN
      have hmSmall : 1 / (2 : ℝ) ^ m < η / 4 :=
        (one_div_two_pow_mono hNm).trans_lt hN
      linarith
    have hexp :
        grExpansion m (chartImage S) ≤ 1 - η / 4 :=
      grExpansion_chartImage_le_of_internalRetention
        hellPos hmPos S hSne hret hdeg
    obtain ⟨A, B, _hAB, hcomplex, hdensity⟩ :=
      hmLarge m hm0 (ChartAmbient ell m)
        (by simp [ChartAmbient]) (chartImage S) hexp
    let T := niceSetOfInterval A B
    have hdensityNice : eps ≤ densityOnNice T S :=
      hdensity.trans (grLocalDensity_chartImage_le_densityOnNice A B S)
    refine ⟨T, ?_, ?_, hdensityNice⟩
    · simpa [T] using hcomplex
    · apply nonempty_carrier_of_densityOnNice_pos T S
      exact heps.trans_le hdensityNice
  · refine ⟨1, by norm_num, 0, 0, ?_⟩
    intro ell _
    refine ⟨0, ?_⟩
    intro m _ S _hSne hret
    have hle := internalRetention_le_one S
    exact False.elim (hη1 (hret.trans hle))

end UniqueGames.BKS
