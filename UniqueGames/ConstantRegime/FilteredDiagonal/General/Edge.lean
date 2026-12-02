import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Mass
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Edge

General two-proof / edge-soundness consequences for the filtered-diagonal gadget.

This file packages the filtered-diagonal Section 7 scalar derivation in general
`q,d` form:

* once all non-singleton folded modes have coefficient at most the bad baseline coefficient,
  acceptance is bounded by baseline plus a singleton-aligned mass term;
* acceptance above baseline forces one aligned singleton label with quantitative mass on both
  endpoints.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Singleton support mass for label `i`. -/
def filteredDiagSingletonSupportMass
    {q m : ℕ} [NeZero q]
    (μ : (Fin m → ZMod q) → ℝ) (i : Fin m) : ℝ :=
  filteredDiagSupportMass μ ({i} : Finset (Fin m))

theorem filteredDiag_exists_aligned_label_of_sum_ge
    {m : ℕ}
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (mu mv : Fin m → ℝ)
    (ε : ℝ)
    (hε : ε ≤ ∑ i : Fin m, Real.sqrt (mu i * mv (σ i))) :
    ∃ i : Fin m, ε / (m : ℝ) ≤ Real.sqrt (mu i * mv (σ i)) := by
  classical
  by_contra hno
  push Not at hno
  have hlt :
      ∀ i : Fin m, Real.sqrt (mu i * mv (σ i)) < ε / (m : ℝ) := by
    intro i
    exact hno i
  have hsumlt :
      ∑ i : Fin m, Real.sqrt (mu i * mv (σ i))
        <
      ∑ _i : Fin m, ε / (m : ℝ) := by
    refine Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Fin m)))
      (f := fun i : Fin m => Real.sqrt (mu i * mv (σ i)))
      (g := fun _i : Fin m => ε / (m : ℝ))
      (fun i _hi => le_of_lt (hlt i)) ?_
    let i0 : Fin m := ⟨0, by omega⟩
    exact ⟨i0, Finset.mem_univ i0, hlt i0⟩
  have hconst :
      ∑ _i : Fin m, ε / (m : ℝ) = ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 by omega)
    field_simp [hm0]
  have : ∑ i : Fin m, Real.sqrt (mu i * mv (σ i)) < ε := by
    simpa [hconst] using hsumlt
  linarith

theorem filteredDiag_exists_aligned_label_with_sq_mass
    {m : ℕ}
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (mu mv : Fin m → ℝ)
    (hmu : ∀ i : Fin m, 0 ≤ mu i)
    (hmv : ∀ i : Fin m, 0 ≤ mv i)
    (hmu_le_one : ∀ i : Fin m, mu i ≤ 1)
    (hmv_le_one : ∀ i : Fin m, mv i ≤ 1)
    (ε : ℝ)
    (hε_nonneg : 0 ≤ ε)
    (hε : ε ≤ ∑ i : Fin m, Real.sqrt (mu i * mv (σ i))) :
    ∃ i : Fin m,
      (ε / m) ^ 2 ≤ mu i ∧
      (ε / m) ^ 2 ≤ mv (σ i) := by
  obtain ⟨i, hi⟩ := filteredDiag_exists_aligned_label_of_sum_ge hm σ mu mv ε hε
  have ht_nonneg : 0 ≤ ε / (m : ℝ) :=
    div_nonneg hε_nonneg (Nat.cast_nonneg m)
  refine ⟨i, ?_, ?_⟩
  · exact ForMathlib.sq_le_left_factor_of_le_sqrt_product
      (hmu i) (hmv (σ i)) (hmv_le_one (σ i)) ht_nonneg hi
  · exact ForMathlib.sq_le_right_factor_of_le_sqrt_product
      (hmu i) (hmu_le_one i) (hmv (σ i)) ht_nonneg hi

theorem filteredDiagEdgeAcceptance_le_of_singleton_other
    {q d Q : ℕ}
    (lineMass otherMass : ℝ)
    (hbad_nonneg : 0 ≤ filteredDiagBadCoeff q d)
    (hother : otherMass ≤ 1 - (1 : ℝ) / Q - lineMass) :
    (1 : ℝ) / Q
        + filteredDiagHonestCoeff q d * lineMass
        + filteredDiagBadCoeff q d * otherMass
      ≤
    filteredDiagBaseline q d Q
      + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * lineMass := by
  unfold filteredDiagBaseline
  have hmul :
      filteredDiagBadCoeff q d * otherMass
        ≤
      filteredDiagBadCoeff q d * (1 - (1 : ℝ) / Q - lineMass) :=
    mul_le_mul_of_nonneg_left hother hbad_nonneg
  nlinarith

theorem filteredDiagAlignedSingletonMass_ge_of_edgeAcceptance_ge_baseline
    {q d Q : ℕ}
    (lineMass acc ε : ℝ)
    (hacc :
      acc ≤
        filteredDiagBaseline q d Q
          + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * lineMass)
    (hgap : 0 < filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
    (hgt : filteredDiagBaseline q d Q + ε ≤ acc) :
    ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) ≤ lineMass := by
  have hmain :
      ε ≤ (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * lineMass := by
    linarith
  exact (div_le_iff₀ hgap).2 (by simpa [mul_comm] using hmain)

theorem exists_aligned_singletonSupportMass_of_edgeAcceptance
    {q m d Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (mu mv : Fin m → ℝ)
    (hmu : ∀ i : Fin m, 0 ≤ mu i)
    (hmv : ∀ i : Fin m, 0 ≤ mv i)
    (hmu_le_one : ∀ i : Fin m, mu i ≤ 1)
    (hmv_le_one : ∀ i : Fin m, mv i ≤ 1)
    (acc ε : ℝ)
    (hε_nonneg : 0 ≤ ε)
    (hgap : 0 < filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
    (hacc :
      acc ≤
        filteredDiagBaseline q d Q
          + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
              * ∑ i : Fin m, Real.sqrt (mu i * mv (σ i)))
    (hgt : filteredDiagBaseline q d Q + ε ≤ acc) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * m)) ^ 2 ≤ mu i ∧
      (ε / ((filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * m)) ^ 2 ≤ mv (σ i) := by
  have hsum :
      ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
        ≤
      ∑ i : Fin m, Real.sqrt (mu i * mv (σ i)) := by
    exact filteredDiagAlignedSingletonMass_ge_of_edgeAcceptance_ge_baseline
      (q := q) (d := d) (Q := Q)
      (lineMass := ∑ i : Fin m, Real.sqrt (mu i * mv (σ i)))
      (acc := acc) (ε := ε) hacc hgap hgt
  obtain ⟨i, hiL, hiR⟩ :=
    filteredDiag_exists_aligned_label_with_sq_mass hm σ mu mv hmu hmv hmu_le_one hmv_le_one
      (ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d))
      (div_nonneg hε_nonneg (le_of_lt hgap)) hsum
  refine ⟨i, ?_, ?_⟩
  · simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, pow_two] using hiL
  · simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, pow_two] using hiR

theorem exists_aligned_singletonSupport_of_coeffAcceptance
    {q m d Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (μu μv : (Fin m → ZMod q) → ℝ)
    (acc ε : ℝ)
    (hμu_nonneg : ∀ c : Fin m → ZMod q, 0 ≤ μu c)
    (hμv_nonneg : ∀ c : Fin m → ZMod q, 0 ≤ μv c)
    (hμu_sum_le_one : ∑ c : Fin m → ZMod q, μu c ≤ 1)
    (hμv_sum_le_one : ∑ c : Fin m → ZMod q, μv c ≤ 1)
    (hupper :
      acc ≤
        filteredDiagBaseline q d Q
          + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
              * ∑ i : Fin m,
                  Real.sqrt
                    (filteredDiagSingletonSupportMass μu i
                      * filteredDiagSingletonSupportMass μv (σ i)))
    (hε_nonneg : 0 ≤ ε)
    (hgap : 0 < filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
    (hgt : filteredDiagBaseline q d Q + ε ≤ acc) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * m)) ^ 2
        ≤ filteredDiagSingletonSupportMass μu i
        ∧
      (ε / ((filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * m)) ^ 2
        ≤ filteredDiagSingletonSupportMass μv (σ i) := by
  refine exists_aligned_singletonSupportMass_of_edgeAcceptance
    (q := q) (m := m) (d := d) (Q := Q) hm σ
    (fun i => filteredDiagSingletonSupportMass μu i)
    (fun i => filteredDiagSingletonSupportMass μv i)
    ?_ ?_ ?_ ?_ acc ε hε_nonneg hgap hupper hgt
  · intro i
    unfold filteredDiagSingletonSupportMass filteredDiagSupportMass
    exact Finset.sum_nonneg (fun c hc => hμu_nonneg c)
  · intro i
    unfold filteredDiagSingletonSupportMass filteredDiagSupportMass
    exact Finset.sum_nonneg (fun c hc => hμv_nonneg c)
  · intro i
    unfold filteredDiagSingletonSupportMass filteredDiagSupportMass
    exact (Finset.sum_le_univ_sum_of_nonneg (fun c => hμu_nonneg c)).trans hμu_sum_le_one
  · intro i
    unfold filteredDiagSingletonSupportMass filteredDiagSupportMass
    exact (Finset.sum_le_univ_sum_of_nonneg (fun c => hμv_nonneg c)).trans hμv_sum_le_one

end

end UniqueGames.ConstantRegime
