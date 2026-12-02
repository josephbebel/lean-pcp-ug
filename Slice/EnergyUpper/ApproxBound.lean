import Slice.EnergyUpper.DyadicApprox
import Slice.Profile.Energy.Convex

/-!
# Energy under uniform approximation and averaging

Two facts about the slice energy `energy` used to pass from indicators to bounded functions:

* `energy_approx_bound`: if `f, g : Slice n r → [0, 1]` satisfy `|f - g| ≤ ε` pointwise, then
  `|energy f - energy g| ≤ 2ε`;
* `energy_avg_le_avg_energy`: the energy of the average of `m` functions is at most the average
  of their energies (convexity).
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Energy approximation bound: if `f, g : Slice n r → [0, 1]` differ by at most `ε` pointwise,
    then their energies differ by at most `2ε`. Each edge term changes by at most `4ε`; summing
    over all edges and dividing by the normalization gives the result. -/
lemma _root_.Slice.UniqueTester.energy_approx_bound (hr : 0 < r) (hrn : r < n)
    (f g : Slice n r → ℝ)
    (hf_bounded : ∀ S, 0 ≤ f S ∧ f S ≤ 1)
    (hg_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1)
    (ε : ℝ) (_hε : 0 ≤ ε) (h_approx : ∀ S, |f S - g S| ≤ ε) :
    |energy f - energy g| ≤ 2 * ε := by
  classical
  -- Denominator analysis
  set denom : ℝ := (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) with hdenom_def
  have hden' : (0 : ℝ) < (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ) :=
    energy_denom_pos hr hrn
  have hdenom_pos : 0 < denom := by
    simp only [denom]
    have two_pos : (0 : ℝ) < 2 := by norm_num
    have h_rearr : (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)
                 = 2 * ((Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ)) := by ring
    rw [h_rearr]
    exact mul_pos two_pos hden'
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos

  -- Rewrite energy using the non-degenerate case formula
  rw [energy_eq_of_denom_ne_zero f hdenom_ne, energy_eq_of_denom_ne_zero g hdenom_ne]

  rw [← sub_div, abs_div, abs_of_pos hdenom_pos]

  -- Per edge, `|Δf² - Δg²| = |Δf - Δg| · |Δf + Δg| ≤ 2ε · 2 = 4ε`, where `Δf = f S - f S'`
  -- and `Δg = g S - g S'`.

  -- Number of edges = |Slice| * r * (n - r)
  have hN_edges : (Finset.univ : Finset (Slice n r)).card * (r * (n - r)) =
      (Fintype.card (Slice n r)) * (r * (n - r)) := by
    rw [Finset.card_univ]

  -- Bound edgeSum difference
  have edgeSum_diff_bound : |edgeSum f - edgeSum g| ≤
      4 * ε * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by
    unfold edgeSum
    rw [← Finset.sum_sub_distrib]
    calc |∑ S : Slice n r,
          (((transitions S).attach.sum fun ab =>
            (f S - f (step S ab.1.1 ab.1.2 (by simp))) ^ 2) -
            ((transitions S).attach.sum fun ab =>
            (g S - g (step S ab.1.1 ab.1.2 (by simp))) ^ 2))|
        ≤ ∑ S : Slice n r,
          |((transitions S).attach.sum fun ab =>
            (f S - f (step S ab.1.1 ab.1.2 (by simp))) ^ 2) -
            ((transitions S).attach.sum fun ab =>
            (g S - g (step S ab.1.1 ab.1.2 (by simp))) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Slice n r,
          ∑ ab ∈ (transitions S).attach,
            |(f S - f (step S ab.1.1 ab.1.2 ab.2)) ^ 2 -
             (g S - g (step S ab.1.1 ab.1.2 ab.2)) ^ 2| := by
          apply Finset.sum_le_sum
          intro S _
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Slice n r, ∑ _ab ∈ (transitions S).attach, 4 * ε := by
          apply Finset.sum_le_sum
          intro S _
          apply Finset.sum_le_sum
          intro ab _
          set S' := step S ab.1.1 ab.1.2 ab.2 with hS'_def
          set Δf := f S - f S' with hΔf_def
          set Δg := g S - g S' with hΔg_def
          -- Use a² - b² = (a + b)(a - b)
          have sq_diff : Δf ^ 2 - Δg ^ 2 = (Δf + Δg) * (Δf - Δg) := by
            have := sq_sub_sq Δf Δg
            linarith [sq Δf, sq Δg, this]
          rw [sq_diff, abs_mul]
          -- Bound |Δf - Δg| ≤ 2ε
          have h_diff_bound : |Δf - Δg| ≤ 2 * ε := by
            calc |Δf - Δg| = |(f S - f S') - (g S - g S')| := rfl
              _ = |(f S - g S) - (f S' - g S')| := by ring_nf
              _ ≤ |f S - g S| + |f S' - g S'| := by
                  have := abs_sub (f S - g S) (f S' - g S')
                  calc |(f S - g S) - (f S' - g S')|
                    = |(f S - g S) + (-(f S' - g S'))| := by rw [sub_eq_add_neg]
                    _ ≤ |f S - g S| + |-(f S' - g S')| := abs_add_le _ _
                    _ = |f S - g S| + |f S' - g S'| := by rw [abs_neg]
              _ ≤ ε + ε := by
                  apply add_le_add
                  · exact h_approx S
                  · exact h_approx S'
              _ = 2 * ε := by ring
          -- Bound |Δf + Δg| ≤ 2
          have h_sum_bound : |Δf + Δg| ≤ 2 := by
            have hΔf_bound : |Δf| ≤ 1 := by
              have hf_S := hf_bounded S
              have hf_S' := hf_bounded S'
              rw [abs_le]
              constructor
              · linarith [hf_S.1, hf_S.2, hf_S'.1, hf_S'.2]
              · linarith [hf_S.1, hf_S.2, hf_S'.1, hf_S'.2]
            have hΔg_bound : |Δg| ≤ 1 := by
              have hg_S := hg_bounded S
              have hg_S' := hg_bounded S'
              rw [abs_le]
              constructor
              · linarith [hg_S.1, hg_S.2, hg_S'.1, hg_S'.2]
              · linarith [hg_S.1, hg_S.2, hg_S'.1, hg_S'.2]
            calc |Δf + Δg| ≤ |Δf| + |Δg| := abs_add_le Δf Δg
              _ ≤ 1 + 1 := add_le_add hΔf_bound hΔg_bound
              _ = 2 := by ring
          calc |Δf + Δg| * |Δf - Δg| ≤ 2 * (2 * ε) :=
                mul_le_mul h_sum_bound h_diff_bound (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
            _ = 4 * ε := by ring
      _ = ∑ S : Slice n r, (transitions S).attach.card * (4 * ε) := by
          apply Finset.sum_congr rfl
          intro S _
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ S : Slice n r, (transitions S).card * (4 * ε) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.card_attach]
      _ = ∑ S : Slice n r, (r * (n - r)) * (4 * ε) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [card_transitions]
          simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt hrn)]
      _ = (Finset.univ : Finset (Slice n r)).card * ((r * (n - r)) * (4 * ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card (Slice n r) : ℝ) * ((r * (n - r) : ℝ) * (4 * ε)) := by
          rw [Finset.card_univ]
      _ = 4 * ε * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by ring

  -- Divide by the normalization `2 · |Slice n r| · r · (n - r)`.
  calc |edgeSum f - edgeSum g| / denom
      ≤ (4 * ε * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) / denom := by
        apply div_le_div_of_nonneg_right edgeSum_diff_bound (le_of_lt hdenom_pos)
    _ = (4 * ε * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) /
        (2 * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) := by rfl
    _ = 2 * ε := by
        have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
          have : 0 < Fintype.card (Slice n r) := card_slice_pos (le_of_lt hrn)
          exact ne_of_gt (Nat.cast_pos.mpr this)
        have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr)
        have h_nr_ne : (n : ℝ) - (r : ℝ) ≠ 0 := by
          rw [sub_ne_zero]; exact_mod_cast (ne_of_gt hrn)
        field_simp [h_card_ne, hr_ne, h_nr_ne]
        ring

/-- Energy convexity for finite averages: for `m > 0` functions `f k`, the energy of their average
    is at most the average of their energies. Induction on `m` from the two-function convexity
    `energy_convex`. -/
lemma _root_.Slice.UniqueTester.energy_avg_le_avg_energy (hr : 0 < r) (hrn : r < n)
    (m : ℕ) (hm : 0 < m) (f : Fin m → (Slice n r → ℝ)) :
    energy (fun S => (1 / (m : ℝ)) * ∑ k : Fin m, f k S) ≤
      (1 / (m : ℝ)) * ∑ k : Fin m, energy (f k) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 => omega
  | 1 =>
    -- Base case: m = 1
    simp
  | (k + 2) =>
    -- Inductive case: m = k + 2 (i.e., at least 2)
    -- Write the average of `k + 2` functions as `λ g₁ + (1 - λ) g₂` with `λ = (k+1)/(k+2)`,
    -- `g₁` the average of the first `k + 1` and `g₂` the last.
    let m' := k + 2
    have hm'_pos : (0 : ℝ) < (m' : ℕ) := by simp [m']; positivity
    have hm'_ne : ((m' : ℕ) : ℝ) ≠ 0 := ne_of_gt hm'_pos
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos

    -- Define λ = (k+1)/(k+2), so 1 - λ = 1/(k+2)
    set lam := ((k + 1 : ℕ) : ℝ) / ((m' : ℕ) : ℝ) with hlam_def
    have hlam_nonneg : 0 ≤ lam := by simp [lam]; positivity
    have hlam_le_one : lam ≤ 1 := by
      simp only [lam, m']
      rw [div_le_one hm'_pos]
      exact_mod_cast Nat.le_succ (k + 1)
    have h_one_sub_lam : 1 - lam = 1 / ((m' : ℕ) : ℝ) := by
      simp only [lam, m']
      field_simp
      simp only [Nat.cast_add, Nat.cast_one]
      ring

    set g₁ := fun S => (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), f (Fin.castSucc i) S with hg₁_def
    set g₂ := f (Fin.last (k + 1)) with hg₂_def

    -- Show the LHS function equals λ * g₁ + (1-λ) * g₂
    have h_avg_eq : (fun S => (1 / ((m' : ℕ) : ℝ)) * ∑ j : Fin m', f j S) =
                    (fun S => lam * g₁ S + (1 - lam) * g₂ S) := by
      funext S
      simp only [g₁, g₂, lam, m', h_one_sub_lam]
      rw [Fin.sum_univ_castSucc]
      field_simp

    -- Two-function convexity, then the induction hypothesis on `g₁`.
    have h_ih := ih (k + 1) (by omega) (by omega : 0 < k + 1) (fun i => f (Fin.castSucc i))
    calc energy (fun S => (1 / ((m' : ℕ) : ℝ)) * ∑ j : Fin m', f j S)
        = energy (fun S => lam * g₁ S + (1 - lam) * g₂ S) := by rw [h_avg_eq]
      _ ≤ lam * energy g₁ + (1 - lam) * energy g₂ :=
          energy_convex hr hrn g₁ g₂ lam hlam_nonneg hlam_le_one
      _ ≤ lam * ((1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), energy (f (Fin.castSucc i))) +
          (1 - lam) * energy g₂ := by gcongr
      _ = (1 / ((m' : ℕ) : ℝ)) * ∑ j : Fin m', energy (f j) := by
          simp only [g₂, lam, m', h_one_sub_lam]
          conv_rhs => rw [Fin.sum_univ_castSucc]
          have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hk1_ne' : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
end
end Slice
