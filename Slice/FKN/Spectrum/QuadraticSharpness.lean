import Slice.FKN.Spectrum.SymmetricQuadratic

/-!
# Attainment of the multislice gap above degree one

If a color and its complement both occupy at least two positions,
testing that two coordinates have that color gives a genuinely
quadratic function. Its projection away from the affine functions
attains the Dirichlet coefficient `2(n - 1)`.
-/

noncomputable section

open scoped BigOperators
open WithLp

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

theorem degreeOne_disjoint_transposition_difference (f : Multislice n c κ → ℝ)
    (hf : IsDegreeOne f) {a b d e : Fin n} (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (u : Multislice n c κ) :
    f u - f (transposeCoords a b u) - f (transposeCoords d e u) +
      f (transposeCoords a b (transposeCoords d e u)) = 0 := by
  obtain ⟨z, coeff, h⟩ := hf
  have hrepr (v : Multislice n c κ) : f v = z + ∑ j, coeff j (v.val j) := by
    rw [congrFun h v]
    simp only [sum_coeff_mul_coordIndicator]
  have hdiff (j : Fin n) :
      coeff j (u.val j) - coeff j ((transposeCoords a b u).val j) -
        coeff j ((transposeCoords d e u).val j) +
        coeff j ((transposeCoords a b (transposeCoords d e u)).val j) = 0 := by
    change coeff j (u.val j) - coeff j (u.val (Equiv.swap a b j)) -
      coeff j (u.val (Equiv.swap d e j)) +
      coeff j (u.val (Equiv.swap d e (Equiv.swap a b j))) = 0
    by_cases hja : j = a
    · subst j
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had hae,
        Equiv.swap_apply_of_ne_of_ne hbd hbe]
      ring
    · by_cases hjb : j = b
      · subst j
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbd hbe,
          Equiv.swap_apply_of_ne_of_ne had hae]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        ring
  have hz : ∑ j, (coeff j (u.val j) - coeff j ((transposeCoords a b u).val j) -
      coeff j ((transposeCoords d e u).val j) +
      coeff j ((transposeCoords a b (transposeCoords d e u)).val j)) = 0 := by
    simp only [hdiff, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hz
  simp only [hrepr]
  linarith

theorem not_degreeOne_coordIndicator_mul_of_four (i : Fin c) {a b d e : Fin n}
    (hab : a ≠ b) (hae : a ≠ e) (hbd : b ≠ d) (hde : d ≠ e)
    (u : Multislice n c κ) (ha : u.val a = i) (hb : u.val b = i)
    (hd : u.val d ≠ i) (he : u.val e ≠ i) :
    ¬ IsDegreeOne (coordIndicator a i * coordIndicator b i : Multislice n c κ → ℝ) := by
  intro h
  have hzero := degreeOne_disjoint_transposition_difference _ h hab hae hbd.symm hde u
  simp [coordIndicator, transposeCoords, permAction, Equiv.swap_apply_def, ha, hb, hd, he,
    hab, hab.symm, hae, hbd, hde] at hzero

/-- The spectral bound above degree one is sharp if some color and its
complement have at least two occurrences apiece. -/
theorem hasEigenvalue_symmetricQuadratic (hsum : ∑ i, κ i = n) (i : Fin c)
    (hi : 2 ≤ κ i) (hnot : 2 ≤ n - κ i) :
    (transpositionLaplacianLp (n := n) κ).HasEigenvalue (2 * ((n : ℝ) - 1)) := by
  classical
  let u := Classical.choice (Multislice.nonempty hsum)
  let yes := Finset.univ.filter (fun j : Fin n => u.val j = i)
  let no := (Finset.univ : Finset (Fin n)) \ yes
  have hyes : yes.card = κ i := u.property i
  have hno : no.card = n - κ i := by
    dsimp [no]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hyes]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < yes.card by omega)
  obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.1 (show 1 < no.card by omega)
  have ha' : u.val a = i := (Finset.mem_filter.1 ha).2
  have hb' : u.val b = i := (Finset.mem_filter.1 hb).2
  have hd' : u.val d ≠ i := by simpa [no, yes] using hd
  have he' : u.val e ≠ i := by simpa [no, yes] using he
  have hae : a ≠ e := fun h => he' (h ▸ ha')
  have hbd : b ≠ d := fun h => hd' (h ▸ hb')
  let q := toLp 2 (coordIndicator (κ := κ) a i * coordIndicator b i)
  let A := affineCoordinateSpan (n := n) κ
  let z := Aᗮ.starProjection q
  have hn : 2 ≤ n := by omega
  have hne : z ≠ 0 := by
    intro hz
    have hq := A.starProjection_add_starProjection_orthogonal q
    change A.starProjection q + z = q at hq
    rw [hz, add_zero] at hq
    have hqA : q ∈ A := hq ▸ A.starProjection_apply_mem q
    exact not_degreeOne_coordIndicator_mul_of_four i hab hae hbd hde u ha' hb' hd' he'
      (isDegreeOne_of_mem_affineCoordinateSpan hqA)
  have hz : z ∈ symmetricQuadraticSpan κ := by
    have h : Aᗮ.starProjection (q + toLp 2 (coordIndicator b i * coordIndicator a i)) ∈
        symmetricQuadraticSpan κ :=
      Submodule.subset_span (Set.mem_range_self ((a, i), (b, i)))
    have hq : toLp 2 (coordIndicator (κ := κ) b i * coordIndicator a i) = q := by
      rw [mul_comm]
    rw [hq, map_add, ← two_smul ℝ] at h
    exact ((symmetricQuadraticSpan κ).smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).1 h
  intro h
  have hmem := symmetricQuadraticSpan_le_eigenspace hn hsum hz
  change Module.End.eigenspace (transpositionLaplacianLp (n := n) κ) (2 * ((n : ℝ) - 1)) = ⊥ at h
  rw [h, Submodule.mem_bot] at hmem
  exact hne hmem

end Slice.FKN
