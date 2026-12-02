import Mathlib.Tactic

/-!
# Finite averages over coordinates

The main lemma of Rao's parallel-repetition argument and the induction after it average
quantities over the coordinates outside a selected set. This file defines the average
`avgOnFinset` over a finite set and the average `avgOutside` over the coordinates of `Fin n`
outside a set, and proves linearity, monotonicity, the concavity bound
`avg √f ≤ √(avg f)`, a Cauchy–Schwarz bound for sums, and the existence of a term below the
average.
-/

namespace Games.Rao

noncomputable section

/-- Average of a real-valued function over a finite set.  The empty average is defined as `0`. -/
def avgOnFinset {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if s.card = 0 then 0 else (∑ i ∈ s, f i) / (s.card : ℝ)

@[simp]
theorem avgOnFinset_empty {ι : Type*} (f : ι → ℝ) :
    avgOnFinset ∅ f = 0 := by
  simp [avgOnFinset]

theorem avgOnFinset_eq_div_of_nonempty {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    avgOnFinset s f = (∑ i ∈ s, f i) / (s.card : ℝ) := by
  have hcard : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  simp [avgOnFinset, hcard]

/-- A nonempty finite-set average can be written as an average over the subtype of points in the
set.  This is useful when a theorem is indexed by the finite coordinate subtype itself. -/
theorem avgOnFinset_eq_subtype_sum_div_of_nonempty {ι : Type*} [Fintype ι]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    avgOnFinset s f =
      (∑ x : {x : ι // x ∈ s}, f x.1) /
        (Fintype.card {x : ι // x ∈ s} : ℝ) := by
  rw [avgOnFinset_eq_div_of_nonempty hs]
  have hsum : (∑ i ∈ s, f i) = ∑ x : {x : ι // x ∈ s}, f x.1 := by
    exact Finset.sum_subtype s (by intro x; rfl) f
  have hcard : (Fintype.card {x : ι // x ∈ s} : ℝ) = (s.card : ℝ) := by
    simp
  rw [hsum, hcard]

theorem avgOnFinset_const_mul {ι : Type*}
    (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    avgOnFinset s (fun i => c * f i) = c * avgOnFinset s f := by
  by_cases hcard : s.card = 0
  · simp [avgOnFinset, hcard]
  · have hs : s.Nonempty := Finset.card_ne_zero.mp hcard
    rw [avgOnFinset_eq_div_of_nonempty hs, avgOnFinset_eq_div_of_nonempty hs]
    rw [← Finset.mul_sum]
    ring

theorem avgOnFinset_mul_const {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    avgOnFinset s (fun i => f i * c) = avgOnFinset s f * c := by
  rw [show (fun i => f i * c) = fun i => c * f i by
    funext i
    ring]
  rw [avgOnFinset_const_mul]
  ring

/-- Finite averages distribute over addition. -/
theorem avgOnFinset_add {ι : Type*}
    (s : Finset ι) (f g : ι → ℝ) :
    avgOnFinset s (fun i => f i + g i) = avgOnFinset s f + avgOnFinset s g := by
  by_cases hcard : s.card = 0
  · simp [avgOnFinset, hcard]
  · have hs : s.Nonempty := Finset.card_ne_zero.mp hcard
    rw [avgOnFinset_eq_div_of_nonempty hs, avgOnFinset_eq_div_of_nonempty hs,
      avgOnFinset_eq_div_of_nonempty hs]
    rw [Finset.sum_add_distrib]
    ring

theorem avgOnFinset_nonneg {ι : Type*}
    (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, i ∈ s → 0 ≤ f i) :
    0 ≤ avgOnFinset s f := by
  by_cases hcard : s.card = 0
  · simp [avgOnFinset, hcard]
  · have hsum : 0 ≤ ∑ i ∈ s, f i := by
      exact Finset.sum_nonneg (by
        intro i hi
        exact hf i hi)
    have hcard_nonneg : 0 ≤ (s.card : ℝ) := by positivity
    simp [avgOnFinset, hcard, div_nonneg hsum hcard_nonneg]

theorem avgOnFinset_le_of_forall_le {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i, i ∈ s → f i ≤ c) :
    avgOnFinset s f ≤ c := by
  by_cases hcard : s.card = 0
  · simp [avgOnFinset, hcard, hc]
  · have hs : s.Nonempty := Finset.card_ne_zero.mp hcard
    have hcard_pos_nat : 0 < s.card := Nat.pos_of_ne_zero hcard
    have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hsum : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, c := by
      exact Finset.sum_le_sum (by
        intro i hi
        exact hf i hi)
    have hsum_const : (∑ i ∈ s, c) = (s.card : ℝ) * c := by
      simp
    rw [avgOnFinset_eq_div_of_nonempty hs f]
    calc
      (∑ i ∈ s, f i) / (s.card : ℝ)
          ≤ ((s.card : ℝ) * c) / (s.card : ℝ) := by
            rw [← hsum_const]
            exact div_le_div_of_nonneg_right hsum hcard_pos.le
      _ = c := by
            field_simp [ne_of_gt hcard_pos]

/-- Concavity of the square root over a finite average: for `f ≥ 0` on `s`,
`avg_s √f ≤ √(avg_s f)`. -/
theorem avgOnFinset_sqrt_le_sqrt_avgOnFinset {ι : Type*}
    (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, i ∈ s → 0 ≤ f i) :
    avgOnFinset s (fun i => Real.sqrt (f i)) ≤ Real.sqrt (avgOnFinset s f) := by
  classical
  by_cases hcard : s.card = 0
  · simp [avgOnFinset, hcard]
  · have hs : s.Nonempty := Finset.card_ne_zero.mp hcard
    have hcard_pos_nat : 0 < s.card := Nat.pos_of_ne_zero hcard
    have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hcard_nonneg : 0 ≤ (s.card : ℝ) := le_of_lt hcard_pos
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := by
      exact Finset.sum_nonneg (by
        intro i hi
        exact hf i hi)
    have hsum_sqrt :
        (∑ i ∈ s, Real.sqrt (f i)) ≤
          Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, f i) := by
      let g : ι → ℝ := fun i => if i ∈ s then f i else 0
      have hg : ∀ i, 0 ≤ g i := by
        intro i
        by_cases hi : i ∈ s
        · simp [g, hi, hf i hi]
        · simp [g, hi]
      have h :=
        Real.sum_sqrt_mul_sqrt_le
          (s := s) (f := fun _ : ι => (1 : ℝ)) (g := g)
          (by
            intro i
            norm_num)
          hg
      calc
        (∑ i ∈ s, Real.sqrt (f i)) =
            ∑ i ∈ s, Real.sqrt (g i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [g, hi]
        _ ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, f i) := by
              simpa [g] using h
    rw [avgOnFinset_eq_div_of_nonempty hs, avgOnFinset_eq_div_of_nonempty hs]
    calc
      (∑ i ∈ s, Real.sqrt (f i)) / (s.card : ℝ)
          ≤ (Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, f i)) /
              (s.card : ℝ) := by
            exact div_le_div_of_nonneg_right hsum_sqrt hcard_nonneg
      _ = Real.sqrt ((∑ i ∈ s, f i) / (s.card : ℝ)) := by
            have hsqrt_card_pos : 0 < Real.sqrt (s.card : ℝ) :=
              Real.sqrt_pos_of_pos hcard_pos
            have hcard_eq :
                (s.card : ℝ) =
                  Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ) := by
              exact (Real.mul_self_sqrt hcard_nonneg).symm
            have hleft :
                (Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, f i)) /
                    (s.card : ℝ) =
                  Real.sqrt (∑ i ∈ s, f i) / Real.sqrt (s.card : ℝ) := by
              let a : ℝ := Real.sqrt (s.card : ℝ)
              let b : ℝ := Real.sqrt (∑ i ∈ s, f i)
              have ha : a ≠ 0 := ne_of_gt hsqrt_card_pos
              change (a * b) / (s.card : ℝ) = b / a
              rw [hcard_eq]
              change (a * b) / (a * a) = b / a
              field_simp [ha]
            have hright :
                Real.sqrt ((∑ i ∈ s, f i) / (s.card : ℝ)) =
                  Real.sqrt (∑ i ∈ s, f i) / Real.sqrt (s.card : ℝ) := by
              exact Real.sqrt_div hsum_nonneg (s.card : ℝ)
            rw [hleft, hright]

/-- If every term of `f` is bounded by a constant plus the corresponding term of `g`, then the
same bound holds for finite averages.  The empty average case only needs the constant to be
nonnegative. -/
theorem avgOnFinset_le_const_add_avgOnFinset_of_forall_le {ι : Type*}
    (s : Finset ι) (f g : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ i, i ∈ s → f i ≤ c + g i) :
    avgOnFinset s f ≤ c + avgOnFinset s g := by
  by_cases hcard : s.card = 0
  · simp [avgOnFinset, hcard, hc]
  · have hs : s.Nonempty := Finset.card_ne_zero.mp hcard
    have hcard_pos_nat : 0 < s.card := Nat.pos_of_ne_zero hcard
    have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hsum : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (c + g i) := by
      exact Finset.sum_le_sum (by
        intro i hi
        exact hfg i hi)
    have hsum_rhs :
        (∑ i ∈ s, (c + g i)) =
          (s.card : ℝ) * c + ∑ i ∈ s, g i := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm]
    rw [avgOnFinset_eq_div_of_nonempty hs f, avgOnFinset_eq_div_of_nonempty hs g]
    calc
      (∑ i ∈ s, f i) / (s.card : ℝ)
          ≤ ((s.card : ℝ) * c + ∑ i ∈ s, g i) / (s.card : ℝ) := by
            rw [← hsum_rhs]
            exact div_le_div_of_nonneg_right hsum hcard_pos.le
      _ = c + (∑ i ∈ s, g i) / (s.card : ℝ) := by
            field_simp [ne_of_gt hcard_pos]

/-- Cauchy–Schwarz on a finite set: if `f i ² ≤ e i` for every `i ∈ s`, then
`∑_{i ∈ s} f i ≤ √(|s| · ∑_{i ∈ s} e i)`. -/
theorem sumOnFinset_le_sqrt_card_mul_sum_of_sq_le {ι : Type*}
    (s : Finset ι) (f e : ι → ℝ)
    (hsq : ∀ i, i ∈ s → f i ^ 2 ≤ e i) :
    (∑ i ∈ s, f i) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, e i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := s)
    (f := fun _ : ι => (1 : ℝ)) (g := f)
  have hcs' : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simpa using hcs
  have hsum_sq : (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, e i := by
    exact Finset.sum_le_sum (by
      intro i hi
      exact hsq i hi)
  have hprod : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, e i := by
    exact le_trans hcs'
      (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg s.card))
  exact Real.le_sqrt_of_sq_le hprod

/-- If a nonempty finite-set average is at most `c`, then some term is at most `c`. -/
theorem exists_le_of_avgOnFinset_le {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) {c : ℝ}
    (havg : avgOnFinset s f ≤ c) :
    ∃ i, i ∈ s ∧ f i ≤ c := by
  by_contra h
  have hgt : ∀ i, i ∈ s → c < f i := by
    intro i hi
    exact lt_of_not_ge (by
      intro hle
      exact h ⟨i, hi, hle⟩)
  have hsum_lt : (∑ i ∈ s, c) < ∑ i ∈ s, f i := by
    exact Finset.sum_lt_sum_of_nonempty hs (by
      intro i hi
      exact hgt i hi)
  have hsum_const : (∑ i ∈ s, c) = (s.card : ℝ) * c := by
    simp
  have hcard_pos_nat : 0 < s.card := Finset.card_pos.mpr hs
  have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast hcard_pos_nat
  have hlt_avg : c < avgOnFinset s f := by
    rw [avgOnFinset_eq_div_of_nonempty hs f]
    have hdiv :
        ((s.card : ℝ) * c) / (s.card : ℝ) <
          (∑ i ∈ s, f i) / (s.card : ℝ) := by
      rw [← hsum_const]
      exact div_lt_div_of_pos_right hsum_lt hcard_pos
    have hcancel : ((s.card : ℝ) * c) / (s.card : ℝ) = c := by
      field_simp [ne_of_gt hcard_pos]
    rwa [hcancel] at hdiv
  exact (not_lt_of_ge havg) hlt_avg

/-- Average over the coordinates outside `S`. -/
def avgOutside {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  avgOnFinset ((Finset.univ : Finset (Fin n)) \ S) f

/-- A nonempty outside-coordinate average can be written as an average over the subtype of
outside coordinates. -/
theorem avgOutside_eq_subtype_sum_div_of_nonempty {n : ℕ}
    (S : Finset (Fin n))
    (hs : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (f : Fin n → ℝ) :
    avgOutside S f =
      (∑ x : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n)) \ S}, f x.1) /
        (Fintype.card {x : Fin n // x ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) := by
  unfold avgOutside
  exact avgOnFinset_eq_subtype_sum_div_of_nonempty hs f

theorem avgOutside_const_mul {n : ℕ}
    (S : Finset (Fin n)) (c : ℝ) (f : Fin n → ℝ) :
    avgOutside S (fun i => c * f i) = c * avgOutside S f := by
  unfold avgOutside
  exact avgOnFinset_const_mul _ c f

theorem avgOutside_mul_const {n : ℕ}
    (S : Finset (Fin n)) (f : Fin n → ℝ) (c : ℝ) :
    avgOutside S (fun i => f i * c) = avgOutside S f * c := by
  unfold avgOutside
  exact avgOnFinset_mul_const _ f c

/-- Outside-coordinate averages distribute over addition. -/
theorem avgOutside_add {n : ℕ}
    (S : Finset (Fin n)) (f g : Fin n → ℝ) :
    avgOutside S (fun i => f i + g i) = avgOutside S f + avgOutside S g := by
  unfold avgOutside
  exact avgOnFinset_add _ f g

theorem avgOutside_nonneg {n : ℕ}
    (S : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, i ∉ S → 0 ≤ f i) :
    0 ≤ avgOutside S f := by
  unfold avgOutside
  exact avgOnFinset_nonneg _ f (by
    intro i hi
    exact hf i (by simpa using hi))

theorem avgOutside_le_of_forall_le {n : ℕ}
    (S : Finset (Fin n)) (f : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i, i ∉ S → f i ≤ c) :
    avgOutside S f ≤ c := by
  unfold avgOutside
  exact avgOnFinset_le_of_forall_le _ f hc (by
    intro i hi
    exact hf i (by simpa using hi))

/-- Concavity of the square root over the average outside `S`: for `f ≥ 0` off `S`,
`avgOutside S √f ≤ √(avgOutside S f)`. -/
theorem avgOutside_sqrt_le_sqrt_avgOutside {n : ℕ}
    (S : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, i ∉ S → 0 ≤ f i) :
    avgOutside S (fun i => Real.sqrt (f i)) ≤ Real.sqrt (avgOutside S f) := by
  unfold avgOutside
  exact avgOnFinset_sqrt_le_sqrt_avgOnFinset _ f (by
    intro i hi
    exact hf i (by simpa using hi))

/-- Outside-coordinate version of
`avgOnFinset_le_const_add_avgOnFinset_of_forall_le`. -/
theorem avgOutside_le_const_add_avgOutside_of_forall_le {n : ℕ}
    (S : Finset (Fin n)) (f g : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ i, i ∉ S → f i ≤ c + g i) :
    avgOutside S f ≤ c + avgOutside S g := by
  unfold avgOutside
  exact avgOnFinset_le_const_add_avgOnFinset_of_forall_le _ f g hc (by
    intro i hi
    exact hfg i (by simpa using hi))

/-- Pointwise outside-coordinate domination implies domination of outside averages. -/
theorem avgOutside_le_avgOutside_of_forall_le {n : ℕ}
    (S : Finset (Fin n)) (f g : Fin n → ℝ)
    (hfg : ∀ i, i ∉ S → f i ≤ g i) :
    avgOutside S f ≤ avgOutside S g := by
  simpa using
    avgOutside_le_const_add_avgOutside_of_forall_le S f g
      (by norm_num : (0 : ℝ) ≤ 0)
      (by
        intro i hi
        simpa using hfg i hi)

/-- If the average outside `S` is at most `c` and there is an outside coordinate, one outside
coordinate has value at most `c`. -/
theorem exists_outside_le_of_avgOutside_le {n : ℕ}
    {S : Finset (Fin n)} (f : Fin n → ℝ) {c : ℝ}
    (hs : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (havg : avgOutside S f ≤ c) :
    ∃ i : Fin n, i ∉ S ∧ f i ≤ c := by
  unfold avgOutside at havg
  rcases exists_le_of_avgOnFinset_le hs f havg with ⟨i, hi, hle⟩
  exact ⟨i, by simpa using hi, hle⟩

end

end Games.Rao
