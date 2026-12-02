import UniqueGames.ConstantRegime.FilteredDiagonal.Binary
import UniqueGames.ConstantRegime.Decoding.DictatorMass
import UniqueGames.ConstantRegime.Triangle.Verifier.LineMassDecoder

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Verifier

Binary `d = 4` filtered-diagonal verifier consequences.

This file bridges the filtered-diagonal support calculus into the existing concrete verifier
pipeline:

* the filtered baseline is `91/128 + 37/(128 Q)`;
* acceptance above that baseline forces singleton dictator mass;
* line-mass acceptance bounds produce explicit quotient decoders with the improved
  `21/128` gap.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section FilteredTriangleScalars

variable {n1 n2 n3 n4 : ℕ}

local notation "G1" => G n1 [n2, n3, n4]
local notation "V1'" => V1 n1

def triangleFilteredRawBaseline (Q : ℕ) : ℝ :=
  (91 : ℝ) / 128 + 37 / (128 * Q)

def triangleFilteredRawCompleteness (Q : ℕ) : ℝ :=
  (7 : ℝ) / 8 + 1 / (8 * Q)

theorem triangleFilteredDiagonalAcceptCoeff_empty :
    triangleFilteredDiagonalAcceptCoeff (∅ : Finset (Fin 3)) = 1 := by
  simp [triangleFilteredDiagonalAcceptCoeff, triangleFilteredDiagonalRawCoeff]

theorem triangleFilteredRawBaseline_eq
    (Q : ℕ) :
    triangleFilteredRawBaseline Q =
      triangleVerifierAcceptance Q ((91 : ℝ) / 128) := by
  unfold triangleFilteredRawBaseline triangleVerifierAcceptance
  field_simp
  ring

theorem triangleFilteredRawCompleteness_eq
    (Q : ℕ) :
    triangleFilteredRawCompleteness Q =
      triangleVerifierAcceptance Q ((7 : ℝ) / 8) := by
  unfold triangleFilteredRawCompleteness triangleVerifierAcceptance
  field_simp
  ring

theorem triangleFilteredRawCompleteness_gt_triangleFilteredRawBaseline
    (Q : ℕ) (hQ : 1 < Q) :
    triangleFilteredRawBaseline Q < triangleFilteredRawCompleteness Q := by
  unfold triangleFilteredRawBaseline triangleFilteredRawCompleteness
  have hQ0 : (Q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hQ))
  have hQ1 : (1 : ℝ) < Q := by
    exact_mod_cast hQ
  field_simp [hQ0]
  nlinarith [hQ1]

lemma triangleFilteredWeight_eq_zero_of_nonempty_not_folded
    (w : Finset (Fin 3) → ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), S ≠ ∅ → w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    {S : Finset (Fin 3)}
    (hne : S ≠ ∅)
    (hnot : ¬ triangleFoldedSupport S) :
    w S = 0 := by
  by_cases hw : w S = 0
  · exact hw
  · exact False.elim (hnot (hsupp S hne hw).1)

theorem triangleFilteredWeightedAcceptance_eq_empty_goodSingleton_badTriple
    (w : Finset (Fin 3) → ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), S ≠ ∅ → w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty) :
    triangleFilteredWeightedAcceptance w
      =
    w ∅
      + (7 : ℝ) / 8 * triangleFilteredSingletonMass w
      + (91 : ℝ) / 128 * triangleFilteredTripleMass w := by
  classical
  unfold triangleFilteredWeightedAcceptance triangleFilteredTripleMass
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Finset (Fin 3))))
      (p := fun S : Finset (Fin 3) => S.card = 1)
      (f := fun S : Finset (Fin 3) => w S * triangleFilteredDiagonalAcceptCoeff S)
  rw [← hsplit]
  have hsingle :
      ∑ S ∈ Finset.univ.filter fun S : Finset (Fin 3) => S.card = 1,
          w S * triangleFilteredDiagonalAcceptCoeff S
        =
      (7 : ℝ) / 8 * triangleFilteredSingletonMass w := by
    unfold triangleFilteredSingletonMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S hS
    have hcard : S.card = 1 := by
      simpa using (Finset.mem_filter.mp hS).2
    rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
    rw [hi, triangleFilteredDiagonalAcceptCoeff_singleton]
    ring
  have hnot :
      ∑ S ∈ Finset.univ.filter fun S : Finset (Fin 3) => ¬S.card = 1,
          w S * triangleFilteredDiagonalAcceptCoeff S
        =
      w ∅ + (91 : ℝ) / 128 * w (Finset.univ : Finset (Fin 3)) := by
    let s : Finset (Finset (Fin 3)) :=
      Finset.univ.filter fun S : Finset (Fin 3) => ¬S.card = 1
    have hempty : (∅ : Finset (Fin 3)) ∈ s := by
      simp [s]
    have hrest :
        ∑ S ∈ s.erase (∅ : Finset (Fin 3)),
            w S * triangleFilteredDiagonalAcceptCoeff S
          =
        w (Finset.univ : Finset (Fin 3)) *
          triangleFilteredDiagonalAcceptCoeff (Finset.univ : Finset (Fin 3)) := by
      apply Finset.sum_eq_single
      · intro S hS hSne
        have hSfilter : S ∈ s := (Finset.mem_erase.mp hS).2
        have hSneEmpty : S ≠ ∅ := by
          intro h
          exact (Finset.mem_erase.mp hS).1 h
        have hSnotCard : S.card ≠ 1 := (Finset.mem_filter.mp hSfilter).2
        have hwzero : w S = 0 := by
          by_cases hw : w S = 0
          · exact hw
          · rcases (triangleFoldedSupport_nonempty_iff_singleton_or_univ S).mp
                (hsupp S hSneEmpty hw) with hsingleton | huniv
            · rcases hsingleton with ⟨i, hi⟩
              exact False.elim (hSnotCard (by simp [hi]))
            · exact False.elim (hSne huniv)
        rw [hwzero]
        ring
      · intro huniv
        exact False.elim (huniv (by native_decide))
    rw [← Finset.add_sum_erase s
      (fun S : Finset (Fin 3) => w S * triangleFilteredDiagonalAcceptCoeff S) hempty]
    rw [hrest, triangleFilteredDiagonalAcceptCoeff_empty,
      triangleFilteredDiagonalAcceptCoeff_univ]
    ring
  rw [hsingle, hnot]
  ring

theorem triangleFilteredSingletonMass_add_triangleFilteredTripleMass_eq_one_sub_empty
    (w : Finset (Fin 3) → ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), S ≠ ∅ → w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1) :
    triangleFilteredSingletonMass w + triangleFilteredTripleMass w = 1 - w ∅ := by
  classical
  have hsum' := hsum
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Finset (Fin 3))))
      (p := fun S : Finset (Fin 3) => S.card = 1)
      (f := fun S : Finset (Fin 3) => w S)
  rw [← hsplit] at hsum'
  have hnot :
      ∑ S ∈ Finset.univ.filter fun S : Finset (Fin 3) => ¬S.card = 1, w S
        =
      w ∅ + w (Finset.univ : Finset (Fin 3)) := by
    let s : Finset (Finset (Fin 3)) :=
      Finset.univ.filter fun S : Finset (Fin 3) => ¬S.card = 1
    have hempty : (∅ : Finset (Fin 3)) ∈ s := by
      simp [s]
    have hrest :
        ∑ S ∈ s.erase (∅ : Finset (Fin 3)), w S
          =
        w (Finset.univ : Finset (Fin 3)) := by
      apply Finset.sum_eq_single
      · intro S hS hSne
        have hSfilter : S ∈ s := (Finset.mem_erase.mp hS).2
        have hSneEmpty : S ≠ ∅ := by
          intro h
          exact (Finset.mem_erase.mp hS).1 h
        have hSnotCard : S.card ≠ 1 := (Finset.mem_filter.mp hSfilter).2
        by_cases hw : w S = 0
        · exact hw
        · rcases (triangleFoldedSupport_nonempty_iff_singleton_or_univ S).mp
              (hsupp S hSneEmpty hw) with hsingleton | huniv
          · rcases hsingleton with ⟨i, hi⟩
            exact False.elim (hSnotCard (by simp [hi]))
          · exact False.elim (hSne huniv)
      · intro huniv
        exact False.elim (huniv (by native_decide))
    rw [← Finset.add_sum_erase s (fun S : Finset (Fin 3) => w S) hempty]
    rw [hrest]
  rw [hnot] at hsum'
  unfold triangleFilteredSingletonMass triangleFilteredTripleMass
  linarith

theorem triangleFilteredWeightedAcceptance_eq_baseline_add_gap_singletonMass
    (w : Finset (Fin 3) → ℝ)
    (Q : ℕ)
    (hsupp :
      ∀ S : Finset (Fin 3), S ≠ ∅ → w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hzero : w ∅ = 1 / Q) :
    triangleFilteredWeightedAcceptance w
      =
    triangleFilteredRawBaseline Q
      + (21 : ℝ) / 128 * triangleFilteredSingletonMass w := by
  have hacc :=
    triangleFilteredWeightedAcceptance_eq_empty_goodSingleton_badTriple
      (w := w) hsupp
  have hmass :=
    triangleFilteredSingletonMass_add_triangleFilteredTripleMass_eq_one_sub_empty
      (w := w) hsupp hsum
  rw [hzero] at hmass
  rw [hacc, hzero]
  unfold triangleFilteredRawBaseline
  have htriple :
      triangleFilteredTripleMass w =
        1 - 1 / (Q : ℝ) - triangleFilteredSingletonMass w := by
    linarith
  rw [htriple]
  ring

theorem le_triangleFilteredSingletonMass_of_acceptance_above_baseline
    (w : Finset (Fin 3) → ℝ)
    (Q : ℕ)
    (ε : ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), S ≠ ∅ → w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hzero : w ∅ = 1 / Q)
    (hacc :
      triangleFilteredRawBaseline Q + ε ≤ triangleFilteredWeightedAcceptance w) :
    (128 : ℝ) / 21 * ε ≤ triangleFilteredSingletonMass w := by
  have hEq :=
    triangleFilteredWeightedAcceptance_eq_baseline_add_gap_singletonMass
      (w := w) (Q := Q) hsupp hsum hzero
  linarith

theorem exists_singleton_of_filteredAcceptance_above_baseline
    (w : Finset (Fin 3) → ℝ)
    (Q : ℕ)
    (ε : ℝ)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hsupp :
      ∀ S : Finset (Fin 3), S ≠ ∅ → w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hzero : w ∅ = 1 / Q)
    (hacc :
      triangleFilteredRawBaseline Q + ε ≤ triangleFilteredWeightedAcceptance w) :
    ∃ i : Fin 3, (128 : ℝ) / 63 * ε ≤ w ({i} : Finset (Fin 3)) := by
  have hmass :
      (128 : ℝ) / 21 * ε ≤ triangleFilteredSingletonMass w := by
    exact le_triangleFilteredSingletonMass_of_acceptance_above_baseline
      (w := w) (Q := Q) (ε := ε) hsupp hsum hzero hacc
  obtain ⟨i, hi⟩ := exists_triangleFilteredSingletonMass_ge_third (w := w) hw_nonneg
  refine ⟨i, ?_⟩
  have hdiv : (128 : ℝ) / 63 * ε = ((128 : ℝ) / 21 * ε) / 3 := by
    ring
  rw [hdiv]
  exact (div_le_div_of_nonneg_right hmass (show (0 : ℝ) ≤ 3 by norm_num)).trans hi

theorem filteredLineMass_ge_of_acceptance_ge_baseline
    (Q : ℕ)
    (lineMass acc ε : ℝ)
    (hacc :
      acc ≤ triangleFilteredRawBaseline Q + (21 : ℝ) / 128 * lineMass)
    (hgt : triangleFilteredRawBaseline Q + ε ≤ acc) :
    (128 : ℝ) / 21 * ε ≤ lineMass := by
  linarith

theorem filtered_exists_aligned_label_with_sq_mass_of_edgeAcceptance
    (σ : Equiv.Perm (Fin 3))
    (Q : ℕ)
    (mu mv : Fin 3 → ℝ)
    (acc ε : ℝ)
    (hmu : ∀ i : Fin 3, 0 ≤ mu i)
    (hmv : ∀ i : Fin 3, 0 ≤ mv i)
    (hmu_le_one : ∀ i : Fin 3, mu i ≤ 1)
    (hmv_le_one : ∀ i : Fin 3, mv i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hacc :
      acc ≤
        triangleFilteredRawBaseline Q
          + (21 : ℝ) / 128 * ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i)))
    (hgt : triangleFilteredRawBaseline Q + ε ≤ acc) :
    ∃ i : Fin 3,
      (((128 : ℝ) / 63) * ε) ^ 2 ≤ mu i ∧
      (((128 : ℝ) / 63) * ε) ^ 2 ≤ mv (σ i) := by
  have hsum :
      (128 : ℝ) / 21 * ε ≤ ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i)) := by
    exact filteredLineMass_ge_of_acceptance_ge_baseline
      (Q := Q)
      (lineMass := ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i)))
      (acc := acc) (ε := ε) hacc hgt
  obtain ⟨i, hiL, hiR⟩ :=
    exists_aligned_label_with_sq_mass
      (σ := σ) (mu := mu) (mv := mv) hmu hmv hmu_le_one hmv_le_one
      ((128 : ℝ) / 21 * ε) (mul_nonneg (by norm_num) hε_nonneg) hsum
  have hscale :
      (((128 : ℝ) / 21 * ε) / 3) ^ 2 = (((128 : ℝ) / 63) * ε) ^ 2 := by
    ring
  refine ⟨i, ?_, ?_⟩
  · rw [← hscale]
    exact hiL
  · rw [← hscale]
    exact hiR

theorem triangle_oneProof_decoder_of_filteredLineMassBound
    (hB : dictatorMassPairingFlipNondegenerate (n1 := n1) (tailDims := [n2, n3, n4]))
    (F : G1 → V1')
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (Q : ℕ)
    (acc ε : ℝ)
    (M : Fin 3 → ℝ)
    (hupper :
      acc ≤ triangleFilteredRawBaseline Q + (21 : ℝ) / 128 * ∑ i : Fin 3, M i)
    (hacc : triangleFilteredRawBaseline Q + ε ≤ acc)
    (hM :
      ∀ i : Fin 3,
        M i ≤
          dictatorMassLambdaMass
            (n1 := n1) (tailDims := [n2, n3, n4])
            F (triangleBasisGenerator a b u v i)) :
    ∃ i : Fin 3,
      ∃ g :
        (G1 ⧸
          (R
            (n1 := n1)
            (tailDims := [n2, n3, n4])
            (triangleBasisGenerator a b u v i)).toAddSubgroup) → V1',
        cosetAgreeProb
            (R :=
              (R
                (n1 := n1)
                (tailDims := [n2, n3, n4])
                (triangleBasisGenerator a b u v i)).toAddSubgroup)
            (F := F) g
          ≥
        (128 : ℝ) / 63 * ε := by
  have hsumMass :
      (128 : ℝ) / 21 * ε ≤ ∑ i : Fin 3, M i := by
    exact filteredLineMass_ge_of_acceptance_ge_baseline
      (Q := Q) (lineMass := ∑ i : Fin 3, M i) (acc := acc) (ε := ε) hupper hacc
  have hsumThird : (32 : ℝ) / 3 * ((4 : ℝ) / 7 * ε) ≤ ∑ i : Fin 3, M i := by
    have hconst : (32 : ℝ) / 3 * ((4 : ℝ) / 7 * ε) = (128 : ℝ) / 21 * ε := by
      ring
    rw [hconst]
    exact hsumMass
  obtain ⟨i, hi⟩ :=
    exists_triangle_lineMass_ge_third (M := M) (ε := (4 : ℝ) / 7 * ε) hsumThird
  have hmass :
      (128 : ℝ) / 63 * ε
        ≤
      dictatorMassLambdaMass
        (n1 := n1) (tailDims := [n2, n3, n4])
        F (triangleBasisGenerator a b u v i) := by
    have hconst : (32 : ℝ) / 9 * ((4 : ℝ) / 7 * ε) = (128 : ℝ) / 63 * ε := by
      ring
    rw [← hconst]
    exact hi.trans (hM i)
  rcases exists_coset_decoder_of_dictator_mass
      (n1 := n1) (tailDims := [n2, n3, n4])
      (hB := hB) (F := F)
      (y := triangleBasisGenerator a b u v i)
      ((128 : ℝ) / 63 * ε) hmass with ⟨g, hg⟩
  exact ⟨i, g, hg⟩

theorem triangle_oneProof_cosetDecoder_of_filteredAcceptanceBound
    (hB : dictatorMassPairingFlipNondegenerate (n1 := n1) (tailDims := [n2, n3, n4]))
    (F : G1 → V1')
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (Q : ℕ)
    (acc ε : ℝ)
    (hupper :
      acc ≤
        triangleFilteredRawBaseline Q
          + (21 : ℝ) / 128 *
            ∑ i : Fin 3,
              dictatorMassLambdaMass
                (n1 := n1) (tailDims := [n2, n3, n4])
                F (triangleBasisGenerator a b u v i))
    (hacc : triangleFilteredRawBaseline Q + ε ≤ acc) :
    ∃ i : Fin 3,
      ∃ g :
        (G1 ⧸
          (R
            (n1 := n1)
            (tailDims := [n2, n3, n4])
            (triangleBasisGenerator a b u v i)).toAddSubgroup) → V1',
        cosetAgreeProb
            (R :=
              (R
                (n1 := n1)
                (tailDims := [n2, n3, n4])
                (triangleBasisGenerator a b u v i)).toAddSubgroup)
            (F := F) g
          ≥
        (128 : ℝ) / 63 * ε := by
  let M : Fin 3 → ℝ := fun i =>
    dictatorMassLambdaMass
      (n1 := n1) (tailDims := [n2, n3, n4])
      F (triangleBasisGenerator a b u v i)
  have hupper' :
      acc ≤ triangleFilteredRawBaseline Q + (21 : ℝ) / 128 * ∑ i : Fin 3, M i := by
    simpa [M] using hupper
  have hM :
      ∀ i : Fin 3,
        M i ≤
          dictatorMassLambdaMass
            (n1 := n1) (tailDims := [n2, n3, n4])
            F (triangleBasisGenerator a b u v i) := by
    intro i
    rfl
  exact triangle_oneProof_decoder_of_filteredLineMassBound
    (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4)
    (hB := hB) (F := F) (a := a) (b := b) (u := u) (v := v)
    (Q := Q) (acc := acc) (ε := ε) (M := M) hupper' hacc hM

end FilteredTriangleScalars

end

end UniqueGames.ConstantRegime
