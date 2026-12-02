import Slice.BKM.Gap.MainTheorem
import Slice.BKM.Gap.FKNBridge

/-!
# Boolean dictators on the BKM multislice

The final step after the multislice FKN (Friedgut–Kalai–Naor) theorem. A Boolean dictator on the
balanced three-colour BKM (Braverman–Khot–Minzer) multislice is either constant or depends on one
coordinate. If a set `A` of density within `1/12` of `1/3` is `ε`-close to such a dictator with
`ε < 1/12`, then the dictator is the indicator of one colour at one coordinate, and `A` is
`ε`-close to that coordinate-colour dictator (`fkn_boolean_dictator_to_bkm_dictator`). The
closeness to a Boolean dictator is a hypothesis here; it comes from
`fkn_multislice_bkm_indicator`.
-/

noncomputable section

open scoped BigOperators

namespace Slice.BKM.Gap

/-- The support `{x : g x = 1}` of a function on the Filmus multislice, pulled back to the BKM
multislice along `bkmToFkn`. -/
def fknSupportOnBkm (n : ℕ)
    (g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ) :
    Finset (MultiSlice n) :=
  Finset.univ.filter (fun x => g (bkmToFkn n x) = 1)

/-- The BKM measure is the uniform average of a set indicator. -/
theorem measure_eq_avg_indicatorFn (n : ℕ) (A : Finset (MultiSlice n)) :
    measure n A = Probability.avg (indicatorFn n A) := by
  unfold measure Probability.avg indicatorFn
  rw [Finset.sum_boole]
  simp

/-- The normalized symmetric-difference measure is the squared distance between two indicators. -/
theorem measureSymmDiff_eq_avg_sq_indicator (n : ℕ)
    (A B : Finset (MultiSlice n)) :
    measureSymmDiff n A B =
      Probability.avg (fun x : MultiSlice n =>
        (indicatorFn n A x - indicatorFn n B x) ^ 2) := by
  have hsum :
      (∑ x : MultiSlice n,
          (indicatorFn n A x - indicatorFn n B x) ^ 2) =
        (((A \ B) ∪ (B \ A)).card : ℝ) := by
    calc
      (∑ x : MultiSlice n,
          (indicatorFn n A x - indicatorFn n B x) ^ 2) =
          ∑ x : MultiSlice n,
            if x ∈ (A \ B) ∪ (B \ A) then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
                simp [indicatorFn, hA, hB]
      _ = (((A \ B) ∪ (B \ A)).card : ℝ) := by
            rw [Finset.sum_boole]
            have hfilter :
                (Finset.univ : Finset (MultiSlice n)).filter
                    (fun x => x ∈ (A \ B) ∪ (B \ A)) =
                  (A \ B) ∪ (B \ A) := by
              ext x
              simp
            rw [hfilter]
  unfold measureSymmDiff measure Probability.avg
  rw [hsum]

/-- The difference of two set densities is bounded by their symmetric-difference density. -/
theorem measure_sub_le_symmDiff (n : ℕ) (hn : 1 ≤ n)
    (A B : Finset (MultiSlice n)) :
    |measure n A - measure n B| ≤ measureSymmDiff n A B := by
  have hVpos : 0 < (Fintype.card (MultiSlice n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨balancedWord n hn⟩)
  have hmean :
      measure n A - measure n B =
        Probability.avg (fun x : MultiSlice n =>
          indicatorFn n A x - indicatorFn n B x) := by
    rw [measure_eq_avg_indicatorFn n A,
      measure_eq_avg_indicatorFn n B, Probability.avg_sub]
  rw [hmean, measureSymmDiff_eq_avg_sq_indicator]
  unfold Probability.avg
  rw [abs_div, abs_of_pos hVpos]
  apply (div_le_div_iff_of_pos_right hVpos).2
  calc
    |∑ x : MultiSlice n, (indicatorFn n A x - indicatorFn n B x)| ≤
        ∑ x : MultiSlice n, |indicatorFn n A x - indicatorFn n B x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : MultiSlice n, (indicatorFn n A x - indicatorFn n B x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
        simp [indicatorFn, hA, hB]

/-- The uniform average of a one-coordinate function is the average of its three color values. -/
theorem avg_coord_value_bkm (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (6 * n)) (h : Fin 3 → ℝ) :
    Probability.avg (fun x : MultiSlice n => h (x.1 i)) =
      (∑ a : Fin 3, h a) / 3 := by
  have hVnat : Fintype.card (MultiSlice n) ≠ 0 :=
    Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨balancedWord n hn⟩)
  have hVne : (Fintype.card (MultiSlice n) : ℝ) ≠ 0 := by
    exact_mod_cast hVnat
  have hinner (a : Fin 3) :
      (∑ x : MultiSlice n, if x.1 i = a then h (x.1 i) else 0) =
        h a * (dictator n i a).card := by
    calc
      (∑ x : MultiSlice n, if x.1 i = a then h (x.1 i) else 0) =
          ∑ x : MultiSlice n, if x.1 i = a then h a else 0 := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxa : x.1 i = a <;> simp [hxa]
      _ = h a * ∑ x : MultiSlice n, if x.1 i = a then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxa : x.1 i = a <;> simp [hxa]
      _ = h a * (dictator n i a).card := by
            rw [Finset.sum_boole]
            simp [dictator]
  have hsum :
      (∑ x : MultiSlice n, h (x.1 i)) =
        ∑ a : Fin 3, h a * (dictator n i a).card := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (MultiSlice n)))
      (g := fun x : MultiSlice n => x.1 i) (f := fun x => h (x.1 i))]
    apply Finset.sum_congr rfl
    intro a ha
    simpa [Finset.sum_filter] using hinner a
  have hcard' (a : Fin 3) :
      (dictator n i a).card / (Fintype.card (MultiSlice n) : ℝ) = 1 / 3 := by
    exact measure_dictator_eq_third n hn i a
  have hsum_card :
      ∑ a : Fin 3, h a * (dictator n i a).card =
        (Fintype.card (MultiSlice n) : ℝ) * (∑ a : Fin 3, h a) / 3 := by
    calc
      ∑ a : Fin 3, h a * (dictator n i a).card =
          ∑ a : Fin 3, h a * ((Fintype.card (MultiSlice n) : ℝ) / 3) := by
            apply Finset.sum_congr rfl
            intro a ha
            have ha' := hcard' a
            field_simp [hVne] at ha'
            calc
              h a * (dictator n i a).card =
                  h a * ((dictator n i a).card * 3 / 3) := by ring
              _ = h a * ((Fintype.card (MultiSlice n) : ℝ) / 3) := by rw [ha']
      _ = (Fintype.card (MultiSlice n) : ℝ) * (∑ a : Fin 3, h a) / 3 := by
        calc
          ∑ a : Fin 3, h a * ((Fintype.card (MultiSlice n) : ℝ) / 3) =
              ∑ a : Fin 3, ((Fintype.card (MultiSlice n) : ℝ) * h a) / 3 := by
                apply Finset.sum_congr rfl
                intro a ha
                ring
          _ = (∑ a : Fin 3, (Fintype.card (MultiSlice n) : ℝ) * h a) / 3 := by
                rw [Finset.sum_div]
          _ = (Fintype.card (MultiSlice n) : ℝ) * (∑ a : Fin 3, h a) / 3 := by
                rw [Finset.mul_sum]
  unfold Probability.avg
  rw [hsum, hsum_card]
  field_simp [hVne]

/-- The same colour-fiber average formula on the Filmus multislice. -/
theorem avg_coord_value_fkn (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (6 * n)) (h : Fin 3 → ℝ) :
    Probability.avg (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
      h (u.1 i)) = (∑ a : Fin 3, h a) / 3 := by
  have htransport :
      Probability.avg (fun x : MultiSlice n => h (x.1 i)) =
        Probability.avg (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
          h (u.1 i)) := by
    calc
      Probability.avg (fun x : MultiSlice n => h (x.1 i)) =
          Probability.avg (fun x : MultiSlice n => h ((bkmToFkn n x).1 i)) := by
            apply congrArg Probability.avg
            funext x
            rfl
      _ = Probability.avg (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
          h (u.1 i)) := by
            simpa using Probability.avg_equiv (bkmToFkn n)
              (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
                h (u.1 i))
  calc
    Probability.avg (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
        h (u.1 i)) = Probability.avg (fun x : MultiSlice n => h (x.1 i)) := htransport.symm
    _ = (∑ a : Fin 3, h a) / 3 := avg_coord_value_bkm n hn i h

/-- A Boolean dictator is the indicator of its pulled-back support. -/
theorem indicatorFn_fknSupportOnBkm_eq (n : ℕ)
    (g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ)
    (hg : Slice.FKN.IsBooleanDictator g) (x : MultiSlice n) :
    indicatorFn n (fknSupportOnBkm n g) x = g (bkmToFkn n x) := by
  rcases hg.2 (bkmToFkn n x) with hz | ho
  · simp [indicatorFn, fknSupportOnBkm, hz]
  · simp [indicatorFn, fknSupportOnBkm, ho]

/-- The measure of the support is the average of the Boolean dictator after pullback. -/
theorem measure_fknSupportOnBkm_eq_avg (n : ℕ)
    (g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ)
    (hg : Slice.FKN.IsBooleanDictator g) :
    measure n (fknSupportOnBkm n g) =
      Probability.avg (fun x : MultiSlice n => g (bkmToFkn n x)) := by
  calc
    measure n (fknSupportOnBkm n g) =
        Probability.avg (indicatorFn n (fknSupportOnBkm n g)) :=
      measure_eq_avg_indicatorFn n (fknSupportOnBkm n g)
    _ = Probability.avg (fun x : MultiSlice n => g (bkmToFkn n x)) := by
      apply congrArg Probability.avg
      funext x
      exact indicatorFn_fknSupportOnBkm_eq n g hg x

/-- The support measure of a Boolean dictator depending on one coordinate is the average of its
three colour values. -/
theorem measure_fknSupportOnBkm_eq_sum_div_three (n : ℕ) (hn : 1 ≤ n)
    (g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ)
    (hg : Slice.FKN.IsBooleanDictator g)
    (i : Fin (6 * n)) (h : Fin 3 → ℝ)
    (hcoord : g = fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
      h (u.1 i)) :
    measure n (fknSupportOnBkm n g) = (∑ a : Fin 3, h a) / 3 := by
  calc
    measure n (fknSupportOnBkm n g) =
        Probability.avg (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
          g u) := by
      rw [measure_fknSupportOnBkm_eq_avg n g hg]
      simpa using Probability.avg_equiv (bkmToFkn n) g
    _ = Probability.avg (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
        h (u.1 i)) := by rw [hcoord]
    _ = (∑ a : Fin 3, h a) / 3 := avg_coord_value_fkn n hn i h

/-- Every color value of a one-coordinate Boolean dictator is Boolean. -/
theorem coord_values_boolean (n : ℕ) (hn : 1 ≤ n)
    (g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ)
    (hg : Slice.FKN.IsBooleanDictator g)
    (i : Fin (6 * n)) (h : Fin 3 → ℝ)
    (hcoord : g = fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
      h (u.1 i)) :
    ∀ a : Fin 3, h a = 0 ∨ h a = 1 := by
  intro a
  have hcardpos : 0 < (dictator n i a).card := by
    let w : MultiSlice n := balancedWord n hn
    have hwpos : 0 < (dictator n i (w.1 i)).card :=
      Finset.card_pos.mpr ⟨w, by simp [dictator]⟩
    have hcard := card_dictator_eq n i a (w.1 i)
    rw [hcard]
    exact hwpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcardpos
  have hbool := hg.2 (bkmToFkn n x)
  rw [hcoord] at hbool
  have hxa : x.1 i = a := (Finset.mem_filter.mp hx).2
  have heval : (bkmToFkn n x).1 i = x.1 i := rfl
  simpa [heval, hxa] using hbool

/-- A sum of three Boolean values can only be `0`, `1`, `2`, or `3`. -/
theorem sum_coord_values_cases (h : Fin 3 → ℝ)
    (hbool : ∀ a, h a = 0 ∨ h a = 1) :
    (∑ a : Fin 3, h a) = 0 ∨
      (∑ a : Fin 3, h a) = 1 ∨
      (∑ a : Fin 3, h a) = 2 ∨
      (∑ a : Fin 3, h a) = 3 := by
  have h0 := hbool (0 : Fin 3)
  have h1 := hbool (1 : Fin 3)
  have h2 := hbool (2 : Fin 3)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;>
    simp only [Fin.sum_univ_three, h0, h1, h2] <;> norm_num

/-- If the sum is one, all colors other than a chosen one have value zero. -/
theorem coord_value_eq_zero_of_ne (h : Fin 3 → ℝ)
    (hbool : ∀ a, h a = 0 ∨ h a = 1)
    (hsum : (∑ a : Fin 3, h a) = 1)
    {a b : Fin 3} (ha : h a = 1) (hab : b ≠ a) : h b = 0 := by
  have hnonneg : ∀ c : Fin 3, 0 ≤ h c := by
    intro c
    rcases hbool c with hc | hc <;> simp [hc]
  have hsum_erase :
      (∑ c ∈ (Finset.univ : Finset (Fin 3)).erase a, h c) + h a =
        ∑ c : Fin 3, h c :=
    Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) h (Finset.mem_univ a)
  have hsum_erase_zero :
      ∑ c ∈ (Finset.univ : Finset (Fin 3)).erase a, h c = 0 := by
    rw [ha, hsum] at hsum_erase
    linarith
  have hbmem : b ∈ (Finset.univ : Finset (Fin 3)).erase a :=
    Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩
  have hle : h b ≤ ∑ c ∈ (Finset.univ : Finset (Fin 3)).erase a, h c :=
    Finset.single_le_sum (fun c hc => hnonneg c) hbmem
  have hbnonneg := hnonneg b
  linarith

/-- The squared distance between `1_A` and a Boolean dictator `g` is the symmetric-difference
distance between `A` and the support of `g`. -/
theorem measureSymmDiff_fknSupportOnBkm_eq_error (n : ℕ)
    (A : Finset (MultiSlice n))
    (g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ)
    (hg : Slice.FKN.IsBooleanDictator g) :
    measureSymmDiff n A (fknSupportOnBkm n g) =
      Probability.avg (fun x : MultiSlice n =>
        (indicatorFn n A x - g (bkmToFkn n x)) ^ 2) := by
  rw [measureSymmDiff_eq_avg_sq_indicator]
  apply congrArg Probability.avg
  funext x
  rw [indicatorFn_fknSupportOnBkm_eq n g hg x]

/-! The case split on the values of a Boolean dictator. -/

/-- **Identifying the dictator.** If `|μ(A) - 1/3| ≤ 1/12`, `ε < 1/12` and
`E[(1_A - g)²] ≤ ε` for a Boolean dictator `g`, then some coordinate `i` and colour `a` satisfy
`measureSymmDiff n A (dictator n i a) ≤ ε`. -/
theorem fkn_boolean_dictator_to_bkm_dictator
    (n : ℕ) (hn : 1 ≤ n) (A : Finset (MultiSlice n)) (ε : ℝ)
    (g : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) → ℝ)
    (hg : Slice.FKN.IsBooleanDictator g)
    (hμ : |measure n A - 1 / 3| ≤ 1 / 12)
    (hε : ε < 1 / 12)
    (herror : Probability.avg (fun x : MultiSlice n =>
      (indicatorFn n A x - g (bkmToFkn n x)) ^ 2) ≤ ε) :
    ∃ (i : Fin (6 * n)) (a : Fin 3),
      measureSymmDiff n A (dictator n i a) ≤ ε := by
  let B := fknSupportOnBkm n g
  have hdiff : |measure n A - measure n B| ≤ ε := by
    calc
      |measure n A - measure n B| ≤ measureSymmDiff n A B :=
        measure_sub_le_symmDiff n hn A B
      _ = Probability.avg (fun x : MultiSlice n =>
          (indicatorFn n A x - g (bkmToFkn n x)) ^ 2) := by
        exact measureSymmDiff_fknSupportOnBkm_eq_error n A g hg
      _ ≤ ε := herror
  have hclose (b : ℝ) (hB : measure n B = b) :
      |b - 1 / 3| ≤ ε + 1 / 12 := by
    calc
      |b - 1 / 3| = |measure n B - 1 / 3| := by rw [hB]
      _ ≤ |measure n B - measure n A| + |measure n A - 1 / 3| :=
        abs_sub_le _ _ _
      _ = |measure n A - measure n B| + |measure n A - 1 / 3| := by
        rw [abs_sub_comm]
      _ ≤ ε + 1 / 12 := add_le_add hdiff hμ
  rcases hg.1 with ⟨v, hv⟩ | ⟨i, h, hcoord⟩
  · have hvbool := hg.2 (bkmToFkn n (balancedWord n hn))
    rw [hv] at hvbool
    rcases hvbool with hv0 | hv1
    · have hBzero : B = ∅ := by
        ext x
        simp [B, fknSupportOnBkm, hv, hv0]
      have hBmeasure : measure n B = 0 := by simp [hBzero, measure]
      have hbad := hclose 0 hBmeasure
      norm_num at hbad
      linarith
    · have hBuniv : B = (Finset.univ : Finset (MultiSlice n)) := by
        ext x
        simp [B, fknSupportOnBkm, hv, hv1]
      have hVne : (Fintype.card (MultiSlice n) : ℝ) ≠ 0 := by
        exact_mod_cast
          (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨balancedWord n hn⟩))
      have hBmeasure : measure n B = 1 := by
        rw [hBuniv]
        unfold measure
        simp [hVne]
      have hbad := hclose 1 hBmeasure
      norm_num at hbad
      linarith
  · have hbool : ∀ a : Fin 3, h a = 0 ∨ h a = 1 :=
      coord_values_boolean n hn g hg i h hcoord
    have hBmeasure : measure n B = (∑ a : Fin 3, h a) / 3 := by
      exact measure_fknSupportOnBkm_eq_sum_div_three n hn g hg i h hcoord
    have hsum : (∑ a : Fin 3, h a) = 1 := by
      rcases sum_coord_values_cases h hbool with h0 | h1 | h2 | h3
      · have hbad := hclose 0 (by rw [hBmeasure, h0]; norm_num)
        norm_num at hbad
        linarith
      · exact h1
      · have hbad := hclose (2 / 3) (by norm_num [hBmeasure, h2])
        norm_num at hbad
        linarith
      · have hbad := hclose 1 (by rw [hBmeasure, h3]; norm_num)
        norm_num at hbad
        linarith
    have hexists : ∃ a : Fin 3, h a = 1 := by
      by_contra hnone
      have hzero : ∀ a : Fin 3, h a = 0 := by
        intro a
        rcases hbool a with ha | ha
        · exact ha
        · exact False.elim (hnone ⟨a, ha⟩)
      have : (∑ a : Fin 3, h a) = 0 := by simp [hzero]
      linarith
    obtain ⟨a, ha⟩ := hexists
    have hzero_of_ne {b : Fin 3} (hab : b ≠ a) : h b = 0 :=
      coord_value_eq_zero_of_ne h hbool hsum ha hab
    have hBdict : B = dictator n i a := by
      ext x
      simp only [B, fknSupportOnBkm, Finset.mem_filter, Finset.mem_univ, true_and,
        dictator]
      constructor
      · intro hx
        have hxcoord : h (x.1 i) = 1 := by
          have heval : (bkmToFkn n x).1 i = x.1 i := rfl
          simpa [hcoord, heval] using hx
        by_contra hne
        have hz := hzero_of_ne hne
        exact (by linarith : False)
      · intro hxa
        calc
          g (bkmToFkn n x) = h ((bkmToFkn n x).1 i) := by rw [hcoord]
          _ = h (x.1 i) := by rfl
          _ = h a := by rw [hxa]
          _ = 1 := ha
    refine ⟨i, a, ?_⟩
    rw [← hBdict]
    exact measureSymmDiff_fknSupportOnBkm_eq_error n A g hg |>.trans_le herror

end Slice.BKM.Gap
