import Slice.FKN.Spectrum.CoordinateProjection

/-!
# The sharp multislice transposition gap

For a function with zero sum, the unnormalized transposition Dirichlet
sum is at least `n` times its squared Euclidean norm. Project onto the
centered coordinate indicators and use induction after deleting one
coordinate for the orthogonal remainder. The bound on this remainder is
strict for a nonzero function, so the second eigenspace consists exactly
of the centered degree-one functions.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

theorem multislice_subsingleton_of_le_one (hn : n ≤ 1) :
    Subsingleton (Multislice n c κ) := by
  constructor
  intro u v
  apply Subtype.ext
  funext j
  have hpos : 0 < κ (u.val j) := by
    rw [← u.property]
    exact Finset.card_pos.2 ⟨j, by simp⟩
  rw [← v.property] at hpos
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
  have heq : k = j := Fin.ext (by have := j.isLt; have := k.isLt; omega)
  subst k
  exact (Finset.mem_filter.1 hk).2.symm

theorem eq_zero_of_sum_zero_of_subsingleton {X : Type*} [Fintype X] [Subsingleton X]
    (f : X → ℝ) (hf : ∑ x, f x = 0) : f = 0 := by
  classical
  funext x
  change f x = (0 : ℝ)
  rw [← hf, Finset.sum_eq_single x]
  · intro y _ h
    exact (h (Subsingleton.elim _ _)).elim
  · simp

theorem transpositionDirichletSum_nonneg (f : Multislice n c κ → ℝ) :
    0 ≤ transpositionDirichletSum f := by
  unfold transpositionDirichletSum
  positivity

theorem sum_mul_transpositionAverage_comm (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    (f g : Multislice n c κ → ℝ) :
    (∑ u, f u * transpositionAverage g u) = ∑ u, transpositionAverage f u * g u := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hcard : (Fintype.card (Multislice n c κ) : ℝ) ≠ 0 := by positivity
  exact (div_left_inj₀ hcard).1 (transpositionAverage_selfAdjoint κ hn f g)

theorem transpositionDirichletSum_add_of_eigen_orthogonal (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) (g r : Multislice n c κ → ℝ) (a : ℝ)
    (heig : transpositionAverage g = fun u => a * g u) (horth : ∑ u, g u * r u = 0) :
    transpositionDirichletSum (g + r) = transpositionDirichletSum g + transpositionDirichletSum r := by
  have hcross : ∑ u, transpositionAverage g u * r u = 0 := by
    simp_rw [heig, mul_assoc, ← Finset.mul_sum, horth, mul_zero]
  have hcross' := (sum_mul_transpositionAverage_comm hn hsum g r).trans hcross
  simp only [transpositionDirichletSum_eq_inner hn]
  have hadd : transpositionAverage (g + r) =
      fun u => transpositionAverage g u + transpositionAverage r u :=
    transpositionAverage_add κ hn g r
  rw [hadd]
  simp only [Pi.add_apply]
  have hpoint (u : Multislice n c κ) :
      (g u + r u) * (g u + r u - (transpositionAverage g u + transpositionAverage r u)) =
        g u * (g u - transpositionAverage g u) + r u * (r u - transpositionAverage r u) +
        2 * (g u * r u) - transpositionAverage g u * r u - g u * transpositionAverage r u := by
    ring
  simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    horth, hcross, hcross', mul_zero, add_zero, sub_zero]
  ring

theorem transpositionDirichletSum_eq_second (hn : 2 ≤ n) (f : Multislice n c κ → ℝ)
    (heig : transpositionAverage f = fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * f u) :
    transpositionDirichletSum f = (n : ℝ) * ∑ u, f u ^ 2 := by
  rw [transpositionDirichletSum_eq_mul_sum_sq_of_eigen hn _ f heig]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
  ring

theorem sum_sq_add_of_sum_mul_eq_zero {X : Type*} [Fintype X] (g r : X → ℝ)
    (horth : ∑ u, g u * r u = 0) :
    (∑ u, (g u + r u) ^ 2) = (∑ u, g u ^ 2) + ∑ u, r u ^ 2 := by
  simp_rw [show ∀ x y : ℝ, (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 by
    intro x y; ring, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

theorem eq_zero_of_short_coordinateFiber_sums (hn : n ≤ 1)
    (r : Multislice (n + 1) c κ → ℝ)
    (hfiber : ∀ (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}),
      ∑ u, r (coordFiberEquiv p i.val i.property u).val = 0) : r = 0 := by
  have : ∀ i : Fin c, Subsingleton (Multislice n c (deleteColor κ i)) := fun _ =>
    multislice_subsingleton_of_le_one hn
  funext u
  let p : Fin (n + 1) := 0
  let i : {i : Fin c // 0 < κ i} := ⟨u.val p, color_pos_of_coordFiber u p⟩
  let e := coordFiberEquiv p i.val i.property
  have h := eq_zero_of_sum_zero_of_subsingleton (fun v => r (e v).val) (hfiber p i)
  simpa [e] using congrFun h (e.symm ⟨u, rfl⟩)

/-- The transposition Poincaré inequality for every multislice, including
zero color multiplicities. Both sides use the counting measure on words. -/
theorem mul_sum_sq_le_transpositionDirichletSum (n : ℕ) {c : ℕ} (κ : Fin c → ℕ)
    (hsum : ∑ i, κ i = n) (f : Multislice n c κ → ℝ) (hf : ∑ u, f u = 0) :
    (n : ℝ) * ∑ u, f u ^ 2 ≤ transpositionDirichletSum f := by
  induction n generalizing κ with
  | zero => simpa using transpositionDirichletSum_nonneg f
  | succ n ih =>
    by_cases hn : 2 ≤ n + 1
    swap
    · have := multislice_subsingleton_of_le_one (κ := κ) (by omega : n + 1 ≤ 1)
      rw [eq_zero_of_sum_zero_of_subsingleton f hf]
      simpa using transpositionDirichletSum_nonneg (0 : Multislice (n + 1) c κ → ℝ)
    obtain ⟨g, _, heig, horth, hfiber⟩ := exists_coordinateProjection hn hsum f hf
    let r := f - g
    have hsplit : g + r = f := by simp [r]
    have horth' : ∑ u, g u * r u = 0 := horth
    have henergy := transpositionDirichletSum_add_of_eigen_orthogonal hn hsum g r _ heig horth'
    rw [hsplit, transpositionDirichletSum_eq_second hn g heig] at henergy
    have hr : ((n + 1 : ℕ) : ℝ) * ∑ u, r u ^ 2 ≤ transpositionDirichletSum r := by
      by_cases hn' : 2 ≤ n
      · have hstrong := mul_sum_sq_le_dirichlet_of_fibers r (fun p i =>
          ih (deleteColor κ i.val) (sum_deleteColor i.val i.property hsum) _ (hfiber p i))
        have hcoef : (↑(n + 1 - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n + 1 - 2 ≤ n by omega)
        have hpos : 0 < (↑(n + 1 - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < n + 1 - 2 by omega)
        have hnorm : 0 ≤ ((n + 1 : ℕ) : ℝ) * ∑ u, r u ^ 2 := by positivity
        apply (mul_le_mul_iff_right₀ hpos).1
        calc
          _ ≤ (n : ℝ) * (((n + 1 : ℕ) : ℝ) * ∑ u, r u ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef hnorm
          _ ≤ _ := by simpa only [mul_assoc, mul_left_comm (↑n : ℝ)] using hstrong
      · rw [eq_zero_of_short_coordinateFiber_sums (by omega) r hfiber]
        simpa using transpositionDirichletSum_nonneg (0 : Multislice (n + 1) c κ → ℝ)
    have hsquares : ∑ u, f u ^ 2 = (∑ u, g u ^ 2) + ∑ u, r u ^ 2 := by
      rw [← hsplit, show (∑ u, (g + r) u ^ 2) = ∑ u, (g u + r u) ^ 2 from rfl]
      exact sum_sq_add_of_sum_mul_eq_zero g r horth'
    rw [henergy, hsquares, mul_add]
    exact add_le_add_right hr _

/-- A remainder with zero sum on each coordinate fiber can only attain
the sharp Poincaré constant if it is zero. -/
theorem eq_zero_of_dirichlet_le_of_fiber_sums (hsum : ∑ i, κ i = n + 1)
    (r : Multislice (n + 1) c κ → ℝ)
    (hfiber : ∀ (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}),
      ∑ u, r (coordFiberEquiv p i.val i.property u).val = 0)
    (hle : transpositionDirichletSum r ≤ ((n + 1 : ℕ) : ℝ) * ∑ u, r u ^ 2) : r = 0 := by
  by_cases hn : 2 ≤ n
  · have hstrong := mul_sum_sq_le_dirichlet_of_fibers r (fun p i =>
      mul_sum_sq_le_transpositionDirichletSum n (deleteColor κ i.val)
        (sum_deleteColor i.val i.property hsum) _ (hfiber p i))
    have hstrong' := hstrong.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    rw [Nat.cast_sub (by omega : 2 ≤ n + 1)] at hstrong'
    have hnR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm : 0 ≤ ∑ u, r u ^ 2 := by positivity
    have hnormZero : ∑ u, r u ^ 2 = 0 := by
      push_cast at hstrong'
      have hz : ((n : ℝ) + 1) * ∑ u, r u ^ 2 ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hz hnR) hnorm
    have hpoint := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => sq_nonneg (r u))).1 hnormZero
    funext u
    exact sq_eq_zero_iff.1 (hpoint u (Finset.mem_univ _))
  · exact eq_zero_of_short_coordinateFiber_sums (by omega) r hfiber

/-- Equality in the mean-zero multislice Poincaré inequality forces degree one. -/
theorem isDegreeOne_of_transpositionDirichletSum_eq (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    (f : Multislice n c κ → ℝ) (hf : ∑ u, f u = 0)
    (heq : transpositionDirichletSum f = (n : ℝ) * ∑ u, f u ^ 2) :
    IsDegreeOne f := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨g, hg, hgeig, horth, hfiber⟩ := exists_coordinateProjection hn hsum f hf
    let r := f - g
    have hsplit : g + r = f := by simp [r]
    have henergy := transpositionDirichletSum_add_of_eigen_orthogonal hn hsum g r _ hgeig horth
    rw [hsplit, transpositionDirichletSum_eq_second hn g hgeig] at henergy
    have hsquares : ∑ u, f u ^ 2 = (∑ u, g u ^ 2) + ∑ u, r u ^ 2 := by
      rw [← hsplit, show (∑ u, (g + r) u ^ 2) = ∑ u, (g u + r u) ^ 2 from rfl]
      exact sum_sq_add_of_sum_mul_eq_zero g r horth
    rw [heq, hsquares, mul_add] at henergy
    have hz := eq_zero_of_dirichlet_le_of_fiber_sums hsum r hfiber (add_left_cancel henergy).ge
    rwa [show f = g from sub_eq_zero.1 hz]

theorem transpositionAverage_second_imp_sum_zero (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ)
    (heig : transpositionAverage f = fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * f u) :
    ∑ u, f u = 0 := by
  have h := congrArg Probability.avg heig
  rw [avg_transpositionAverage_eq κ hn, Probability.avg_mul_left] at h
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 1 - ((n : ℝ) - 3) / ((n : ℝ) - 1) ≠ 0 := by
    intro hz
    have hdiv : ((n : ℝ) - 3) / ((n : ℝ) - 1) = 1 := by linarith
    have := (div_eq_iff (by linarith : (n : ℝ) - 1 ≠ 0)).1 hdiv
    linarith
  have hzero : Probability.avg f = 0 := (mul_eq_zero.1 (show
    (1 - ((n : ℝ) - 3) / ((n : ℝ) - 1)) * Probability.avg f = 0 by rw [sub_mul, one_mul, ← h, sub_self])).resolve_left he
  by_cases hcard : Fintype.card (Multislice n c κ) = 0
  · have : IsEmpty (Multislice n c κ) := Fintype.card_eq_zero_iff.1 hcard
    simp
  · have hne : (Fintype.card (Multislice n c κ) : ℝ) ≠ 0 := by exact_mod_cast hcard
    exact (div_eq_zero_iff.1 hzero).resolve_right hne

/-- Every real eigenfunction with eigenvalue `(n - 3) / (n - 1)` has degree one. -/
theorem isDegreeOne_of_transpositionAverage_second (hn : 2 ≤ n)
    (hsum : ∑ i, κ i = n) (f : Multislice n c κ → ℝ)
    (heig : transpositionAverage f = fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * f u) :
    IsDegreeOne f :=
  isDegreeOne_of_transpositionDirichletSum_eq hn hsum f
    (transpositionAverage_second_imp_sum_zero hn f heig)
    (transpositionDirichletSum_eq_second hn f heig)

end Slice.FKN
