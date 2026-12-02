import Slice.FKN.Spectrum.TranspositionGap
import Slice.FKN.ExactDictators

/-!
# The multislice edge-expansion lower bound

Apply the transposition Poincaré inequality to the centered indicator
of a set. This gives the edge bound with the same uniform transposition
normalization as `expansion`.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

theorem avg_sq_mul_le_transpositionInner (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    (f : Multislice n c κ → ℝ) (hf : Probability.avg f = 0) :
    (2 / ((n : ℝ) - 1)) * Probability.avg (fun u => f u ^ 2) ≤
      Probability.avg (fun u => f u * (f u - transpositionAverage f u)) := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hcard : 0 < (Fintype.card (Multislice n c κ) : ℝ) := by positivity
  have hzero := (div_eq_zero_iff.1 hf).resolve_right hcard.ne'
  have h := mul_sum_sq_le_transpositionDirichletSum n κ hsum f hzero
  rw [transpositionDirichletSum_eq_inner hn f] at h
  have h' := div_le_div_of_nonneg_right h hcard.le
  simp only [mul_div_assoc] at h'
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hscale : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  apply (mul_le_mul_iff_right₀ hscale).1
  calc
    _ = (n : ℝ) * Probability.avg (fun u => f u ^ 2) := by
      field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
    _ ≤ _ := by simpa only [Probability.avg, mul_div_assoc, mul_assoc] using h'

/-- The centered indicator has variance `v * (1 - v)` and normalized
Dirichlet form `v * expansion A`. -/
theorem centeredIndicator_average_identities (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty) :
    let f : Multislice n c κ → ℝ := fun u => (if u ∈ A then 1 else 0) - vol A
    Probability.avg f = 0 ∧ Probability.avg (fun u => f u ^ 2) = vol A * (1 - vol A) ∧
      Probability.avg (fun u => f u * (f u - transpositionAverage f u)) = vol A * expansion A := by
  classical
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  let g : Multislice n c κ → ℝ := fun u => if u ∈ A then 1 else 0
  let v : ℝ := vol A
  let f : Multislice n c κ → ℝ := fun u => g u - v
  have havg : Probability.avg g = v := by
    simpa [g, v, vol] using Probability.avg_indicator_finset A
  have hf : Probability.avg f = 0 := by
    dsimp [f]
    rw [Probability.avg_sub, Probability.avg_const, havg, sub_self]
  have hsq (u : Multislice n c κ) : g u ^ 2 = g u := by
    by_cases hu : u ∈ A <;> simp [g, hu]
  have hvar : Probability.avg (fun u => f u ^ 2) = v * (1 - v) := by
    have hpoint (u : Multislice n c κ) :
        f u ^ 2 = g u + (-(2 * v)) * g u + v ^ 2 := by
      dsimp [f]
      linear_combination hsq u
    simp_rw [hpoint]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_mul_left,
      Probability.avg_const, havg]
    ring
  have htrans : transpositionAverage f = fun u => transpositionAverage g u - v := by
    have hadd : transpositionAverage f =
        transpositionAverage (fun u => g u + (fun _ : Multislice n c κ => -v) u) := by
      congr 1
    rw [hadd, transpositionAverage_add κ hn, transpositionAverage_const κ hn]
    funext u
    exact (sub_eq_add_neg _ _).symm
  have hinner :
      Probability.avg (fun u => f u * (f u - transpositionAverage f u)) =
        v - Probability.avg (fun u => g u * transpositionAverage g u) := by
    have hpoint (u : Multislice n c κ) :
        f u * (f u - transpositionAverage f u) =
          (g u - g u * transpositionAverage g u) -
          v * (g u - transpositionAverage g u) := by
      rw [htrans]
      dsimp [f]
      linear_combination hsq u
    simp_rw [hpoint]
    rw [Probability.avg_sub, Probability.avg_sub, Probability.avg_mul_left, Probability.avg_sub,
      avg_transpositionAverage_eq κ hn, sub_self, mul_zero, sub_zero, havg]
  have hv : 0 < v := by
    have hpos := hA.card_pos
    dsimp [v, vol]
    positivity
  have hexp := expansion_eq_one_sub_transposition_inner n c κ hn hsum A hA
  change expansion A = 1 - (1 / v) * Probability.avg (fun u => g u * transpositionAverage g u)
    at hexp
  refine ⟨hf, hvar, ?_⟩
  change Probability.avg (fun u => f u * (f u - transpositionAverage f u)) = v * expansion A
  rw [hinner, hexp]
  field_simp [hv.ne']

/-- A nonempty set of volume `v` has expansion at least
`2(1 - v) / (n - 1)` under a uniform transposition. -/
theorem expansion_ge_spectral_bound (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty) :
    2 * (1 - vol A) / ((n : ℝ) - 1) ≤ expansion A := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hv : 0 < vol A := by
    have := hA.card_pos
    unfold vol
    positivity
  obtain ⟨hf, hvar, hinner⟩ := centeredIndicator_average_identities hn hsum A hA
  have h := avg_sq_mul_le_transpositionInner hn hsum _ hf
  rw [hvar, hinner] at h
  apply (mul_le_mul_iff_right₀ hv).1
  convert h using 1
  ring

theorem isDegreeOne_indicator_of_expansion_eq_spectral_bound (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) (A : Finset (Multislice n c κ)) (hA : A.Nonempty)
    (htight : expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1)) :
    IsDegreeOne (fun u => if u ∈ A then (1 : ℝ) else 0) := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hcard : (Fintype.card (Multislice n c κ) : ℝ) ≠ 0 := by positivity
  let g : Multislice n c κ → ℝ := fun u => if u ∈ A then 1 else 0
  let f : Multislice n c κ → ℝ := fun u => g u - vol A
  obtain ⟨hf, hvar, hinner⟩ := centeredIndicator_average_identities hn hsum A hA
  have hf' : Probability.avg f = 0 := hf
  have hnorm :
      ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        Probability.avg (fun u => f u * (f u - transpositionAverage f u)) =
        (n : ℝ) * Probability.avg (fun u => f u ^ 2) := by
    rw [← show _ = Probability.avg (fun u => f u ^ 2) from hvar.symm,
      show Probability.avg (fun u => f u * (f u - transpositionAverage f u)) = _ from hinner,
      htight]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
  have heq : transpositionDirichletSum f = (n : ℝ) * ∑ u, f u ^ 2 := by
    rw [transpositionDirichletSum_eq_inner hn f]
    apply (div_left_inj₀ hcard).1
    simpa only [Probability.avg, ← mul_div_assoc] using hnorm
  have hg := isDegreeOne_of_transpositionDirichletSum_eq hn hsum f
    ((div_eq_zero_iff.1 hf').resolve_right hcard) heq
  change IsPolyDegreeOne g
  have heqf : g = fun u => f u + vol A := by
    funext u
    exact (sub_add_cancel (g u) (vol A)).symm
  rw [heqf]
  exact hg.add (isPolyDegreeOne_const (vol A))

/-- Every family with a degree-one indicator attains the expansion
bound, including on compositions with singleton colors. -/
theorem expansion_eq_spectral_bound_of_isDegreeOne_indicator (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty)
    (hdeg : IsDegreeOne (fun u => if u ∈ A then (1 : ℝ) else 0)) :
    expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1) := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hv : 0 < vol A := by
    have := hA.card_pos
    unfold vol
    positivity
  let f : Multislice n c κ → ℝ := fun u => (if u ∈ A then 1 else 0) - vol A
  obtain ⟨hf, hvar, hinner⟩ := centeredIndicator_average_identities hn hsum A hA
  have hf' : Probability.avg f = 0 := hf
  have hfdeg : IsDegreeOne f := by
    change IsPolyDegreeOne f
    unfold f
    simpa only [sub_eq_add_neg] using hdeg.add (isPolyDegreeOne_const (-vol A))
  have heig := transpositionAverage_degreeOne hn hsum hpos hfdeg
  simp only [hf', zero_add, sub_zero] at heig
  let e : ℝ := ((n : ℝ) - 3) / ((n : ℝ) - 1)
  have he (u : Multislice n c κ) : f u * (f u - transpositionAverage f u) =
      (1 - e) * f u ^ 2 := by
    rw [heig]
    dsimp [e]
    ring
  have hid : (1 - e) * (vol A * (1 - vol A)) = vol A * expansion A := by
    change Probability.avg (fun u => f u * (f u - transpositionAverage f u)) = _ at hinner
    simp_rw [he, Probability.avg_mul_left] at hinner
    rw [show Probability.avg (fun u => f u ^ 2) = _ from hvar] at hinner
    exact hinner
  apply mul_left_cancel₀ hv.ne'
  rw [← hid]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [e]
  field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
  ring

theorem expansion_eq_spectral_bound_iff_isDegreeOne_indicator (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty) :
    expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1) ↔
      IsDegreeOne (fun u => if u ∈ A then (1 : ℝ) else 0) :=
  ⟨isDegreeOne_indicator_of_expansion_eq_spectral_bound hn hsum A hA,
    expansion_eq_spectral_bound_of_isDegreeOne_indicator hn hsum hpos A hA⟩

/-- Equality in the multislice edge-expansion bound forces a dictator
when every color has multiplicity at least two. -/
theorem expansion_eq_spectral_bound_forces_dictator (hn : 2 ≤ n) (hc : 0 < c)
    (hsum : ∑ i, κ i = n) (hκ : ∀ i, 2 ≤ κ i) (A : Finset (Multislice n c κ))
    (hA : A.Nonempty) (htight : expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1)) :
    ∃ (j : Fin n) (S : Finset (Fin c)), ∀ u : Multislice n c κ, u ∈ A ↔ u.val j ∈ S := by
  let g : Multislice n c κ → ℝ := fun u => if u ∈ A then 1 else 0
  have hb : IsBooleanFun g := by
    intro u
    by_cases hu : u ∈ A <;> simp [g, hu]
  obtain ⟨j, S, hS⟩ := boolean_degree_one_fkn_dictator hc hsum hκ g
    (isDegreeOne_indicator_of_expansion_eq_spectral_bound hn hsum A hA htight) hb
  refine ⟨j, S, fun u => ?_⟩
  have h := hS u
  by_cases hu : u ∈ A <;> by_cases hs : u.val j ∈ S <;> simp [g, hu, hs] at h ⊢

/-- For a nonempty family with at least two copies of each color, the
extremizers are exactly the dictator families. The selected colors have
total multiplicity equal to the volume times the number of coordinates. -/
theorem expansion_eq_spectral_bound_iff_dictator (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) (hκ : ∀ i, 2 ≤ κ i) (A : Finset (Multislice n c κ)) (hA : A.Nonempty) :
    expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1) ↔
    ∃ (j : Fin n) (S : Finset (Fin c)), A = dictatorSet j S ∧
      vol A * (n : ℝ) = ∑ i ∈ S, (κ i : ℝ) := by
  constructor
  · intro htight
    have hc : 0 < c := by
      obtain ⟨u, _⟩ := hA
      exact Nat.zero_lt_of_lt (u.val ⟨0, by omega⟩).isLt
    obtain ⟨j, S, hj⟩ := expansion_eq_spectral_bound_forces_dictator hn hc hsum hκ A hA htight
    have hEq : A = dictatorSet j S := Finset.ext fun u => by
      simpa [dictatorSet] using hj u
    refine ⟨j, S, hEq, ?_⟩
    rw [hEq, show vol (dictatorSet (κ := κ) j S) = _ from vol_dictatorSet j S hsum]
    have hnR : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    exact div_mul_cancel₀ _ hnR
  · rintro ⟨j, S, rfl, _⟩
    exact expansion_dictatorSet j S hsum hn hA

end Slice.FKN
