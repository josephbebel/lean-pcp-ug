import Slice.Profile.Identity
import Slice.PermAction
import Slice.EnergyUpper
import Slice.Walk
import Slice.Dictator.Defs
import Mathlib.LinearAlgebra.Lagrange
import Slice.BlockBump.AvgMinTail
import Slice.Johnson.Lagrange
import Slice.Johnson.DegreeProj
import Slice.Conditional.Mean
import Slice.Conditional.MeanIndicator
import Slice.Conditional.Variance
import Slice.CardFilter
open Finset

/-!
# A biased coordinate and the energy gap to an aligned star

For a function `g` on the Johnson slice `Slice n r` with large global mean, this file finds a
highly biased coordinate and bounds the energy gap between `g` and the aligned star at that
coordinate. It does not establish L¹-closeness to a dictator.

## Main results

* `highly_biased_coordinate_exists`: if the global mean satisfies `μ ≥ 1 - γ`, some coordinate
  `j` has conditional mean `α_j ≥ 1 - γ`.
* `energy_dictator_exact`: the dictator `Dict_j` has energy `1/n`; `energy_aligned_star` bounds
  the energy of the aligned star `λ + (1 - λ) Dict_j`.
* `energy_decomposition_by_fibers`, `energy_decomposition_averaged`, `fiber_energy_ratio`: the
  energy as a sum of energies on the coordinate fibers `{S : i ∈ S}` and `{S : i ∉ S}`.
* `permAct_isometry`, `markovOp_equivariant`: the coordinate permutations act isometrically and
  commute with the Johnson walk; `spectral_gap_higher_degrees`: `1 - λ_d ≥ 1 - λ_1` for `d ≥ 2`.
* `variance_in_fiber_correspondence`, `variance_out_fiber_correspondence`: the conditional
  variances on the coordinate fibers are variances of functions on `Slice (n-1) (r-1)` and
  `Slice (n-1) r`.
* `energy_via_profile`, `energy_gap_to_aligned_star`: if `∑ᵢ (1 - αᵢ) ≤ n γ` for a
  `[0, 1]`-valued `g`, then `E(g) ≤ n (n - 1)/(n - r)² · γ`, hence
  `E(g) - E(alignedStar μ j θ) ≤ C γ` for some `C > 0` (the proof takes the same constant).

Neither the biased-coordinate argument nor the energy-gap bound assumes bounded influences.
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-! ### The energy denominator -/



/-- The energy normalization denominator `2 · card(Slice n r) · r(n-r)` is nonzero. -/
lemma _root_.Slice.UniqueTester.energy_denom_ne_zero (hr : 0 < r) (hrn : r < n) :
    (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) ≠ 0 := by
  have h1 : (2 : ℝ) ≠ 0 := by norm_num
  have h2 : (0 : ℝ) < Fintype.card (Slice n r) := by
    have : (0 : ℕ) < Fintype.card (Slice n r) := card_slice_pos (Nat.le_of_lt hrn)
    exact_mod_cast this
  have h3 : (0 : ℝ) < r := by exact_mod_cast hr
  have h4 : (0 : ℝ) < (n - r : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hrn)
  apply mul_ne_zero
  apply mul_ne_zero
  · exact h1
  · exact h2.ne'
  · exact (mul_pos h3 h4).ne'

/--
**Existence of a highly biased coordinate.**

If a function `g : Slice n r → ℝ` has global mean `μ ≥ 1-γ`, then there exists a
coordinate `j` with conditional mean `α_j = conditionalMean g j ≥ 1-γ`.

**Proof**: By the sum identity `∑_j α_j = n·μ` (see `sum_conditionalMean`), if all
conditional means were strictly less than `1-γ`, then `n·μ < n·(1-γ)`, contradicting
`μ ≥ 1-γ`. Hence some coordinate achieves `α_j ≥ 1-γ` by pigeonhole.
-/
theorem _root_.Slice.UniqueTester.highly_biased_coordinate_exists
    (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ)
    (μ : ℝ) (hμ : μ = mean g)
    (γ : ℝ)
    (h_high_mean : μ ≥ 1 - γ) :
    ∃ (j : Fin n),
      conditionalMean g j ≥ 1 - γ := by
  by_contra h
  push Not at h

  have h_sum := sum_conditionalMean hr hrn g
  have h_avg_eq : avg g = μ := by unfold mean at hμ; exact hμ.symm
  rw [h_avg_eq] at h_sum

  -- Since all conditional means are < 1 - γ, their sum is < n * (1 - γ)
  have h_sum_lt : (∑ j : Fin n, conditionalMean g j) < n * (1 - γ) := by
    have hn_pos : 0 < n := by omega
    have h_all_le : ∀ j : Fin n, conditionalMean g j ≤ 1 - γ := fun j => le_of_lt (h j)

    have h_strict : (∑ j : Fin n, conditionalMean g j) < (∑ _j : Fin n, (1 - γ)) := by
      refine Finset.sum_lt_sum ?hle_all ?hexists
      · intro j _
        exact h_all_le j
      · let j0 : Fin n := ⟨0, hn_pos⟩
        refine ⟨j0, by simp, ?_⟩
        exact h j0

    have h_const : (∑ _j : Fin n, (1 - γ)) = n * (1 - γ) := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul, Fintype.card_fin]

    rw [h_const] at h_strict
    exact h_strict

  rw [h_sum] at h_sum_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le r) hrn)

  -- Cancel n from both sides to get μ < 1 - γ
  have h_mu_lt : μ < 1 - γ := by
    calc μ = (n * μ) / n := by field_simp
         _ < (n * (1 - γ)) / n := by exact div_lt_div_of_pos_right h_sum_lt hn_pos
         _ = 1 - γ := by field_simp

  linarith

/-- Energy of a `{0,1}`-valued function is at most `1/2`.

For any function taking values in `{0,1}`, each squared difference `(f S - f T)²` is
at most `1`. Summing over all transitions and normalizing gives `energy f ≤ 1/2`. -/
lemma _root_.Slice.UniqueTester.energy_01_le_half (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (h01 : ∀ S, f S = 0 ∨ f S = 1) :
    energy f ≤ 1 / 2 := by
  have h_denom_pos := energy_denom_pos hr hrn
  have h_denom_ne := energy_denom_ne_zero hr hrn
  rw [energy_eq_of_denom_ne_zero _ h_denom_ne]

  -- Bound edgeSum: each squared difference is ≤ 1, and there are card × r × (n-r) terms total
  have h_edgeSum_bound : edgeSum f ≤ (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by
    unfold edgeSum
    trans (Finset.univ : Finset (Slice n r)).sum fun S => (transitions S).card
    · apply Finset.sum_le_sum
      intro S _
      trans (transitions S).attach.sum fun (_ab : {x // x ∈ transitions S}) => (1 : ℝ)
      · apply Finset.sum_le_sum
        intro ab _
        have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
          simp
        rcases h01 S with hS0 | hS1
        · rcases h01 (step S ab.1.1 ab.1.2 hmem) with hT0 | hT1
          · simp [hS0, hT0]
          · simp [hS0, hT1]
        · rcases h01 (step S ab.1.1 ab.1.2 hmem) with hT0 | hT1
          · simp [hS1, hT0]
          · simp [hS1, hT1]
      · simp [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
    · conv_lhs => arg 2; ext S; rw [card_transitions]
      rw [Finset.sum_const, Finset.card_univ]
      simp only [nsmul_eq_mul]
      push_cast
      rw [Nat.cast_sub (le_of_lt hrn)]

  calc edgeSum f / ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ))
      ≤ ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) /
        ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) := by
          apply div_le_div_of_nonneg_right h_edgeSum_bound
          have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) :=
            Nat.cast_pos.mpr (card_slice_pos (le_of_lt hrn))
          have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
          have h_nr_pos : (0 : ℝ) < n - r := by
            have : 0 < n - r := Nat.sub_pos_of_lt hrn
            rw [← Nat.cast_sub (le_of_lt hrn)]
            exact Nat.cast_pos.mpr this
          have : (0 : ℝ) < (r * (n - r) : ℝ) := by
            exact mul_pos h_r_pos h_nr_pos
          have h_two_pos : (0 : ℝ) < 2 := by norm_num
          exact le_of_lt (mul_pos (mul_pos h_two_pos h_card_pos) this)
    _ = 1 / 2 := by
          have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) :=
            Nat.cast_pos.mpr (card_slice_pos (le_of_lt hrn))
          have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
          have h_nr_pos : (0 : ℝ) < n - r := by
            have : 0 < n - r := Nat.sub_pos_of_lt hrn
            rw [← Nat.cast_sub (le_of_lt hrn)]
            exact Nat.cast_pos.mpr this
          have h_prod_pos : (0 : ℝ) < (r * (n - r) : ℝ) := by
            exact mul_pos h_r_pos h_nr_pos
          have h_denom_pos' : (0 : ℝ) < (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) :=
            mul_pos h_card_pos h_prod_pos
          field_simp [ne_of_gt h_denom_pos']

/--
The dictator `Dict_j` has energy at most `C / n` for some `C > 0`: `C = 1` when `1 < r`, where
the energy is exactly `1/n` (`energy_dictator_exact`), and `C = n` when `r = 1`, where
`energy_01_le_half` bounds the energy by `1/2`.

Since `C` is chosen after `n`, `r` and `j`, the inequality alone carries no uniformity in `n`.
-/
lemma _root_.Slice.UniqueTester.energy_dictator
    (hr : 0 < r) (hrn : r < n)
    (j : Fin n) :
    ∃ (C_θ : ℝ), 0 < C_θ ∧
      energy (dictator (n := n) (r := r) j) ≤ C_θ / n := by
  by_cases h1r : 1 < r
  · -- Case `1 < r`: the energy is exactly `1/n`, by `profileIdentity_dictator`.
    use 1
    constructor
    · norm_num
    · have h_eq : dictator (n := n) (r := r) j = coordIndicator (n := n) (m := r) j := by
        ext S
        rfl
      rw [h_eq]
      let U := (Finset.univ : Finset (Slice n r)).filter (fun S => j ∈ S.1)
      have ⟨h_energy, _⟩ := profileIdentity_dictator h1r hrn j
      have h_eq_U : coordIndicator (n := n) (m := r) j = indicator U := by
        ext S
        unfold indicator coordIndicator
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h_eq_U, h_energy]
  · -- Case `r = 1`: take `C = n`; a `{0,1}`-valued function has energy at most `1/2`.
    have hr_eq : r = 1 := by omega
    have hn_ge : 2 ≤ n := by omega
    use n
    constructor
    · exact Nat.cast_pos.mpr (by omega : 0 < n)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)
      have : (n : ℝ) / n = 1 := by field_simp
      rw [this]
      have h01 : ∀ S, dictator (n := n) (r := r) j S = 0 ∨ dictator (n := n) (r := r) j S = 1 := by
        intro S
        unfold dictator
        by_cases h : j ∈ S.val <;> simp [h]
      have : energy (dictator (n := n) (r := r) j) ≤ 1 / 2 :=
        energy_01_le_half hr hrn (dictator (n := n) (r := r) j) h01
      linarith

/-- Exact energy of a dictator on the slice: `E(Dict_j) = 1/n`.

For `1 < r` this follows from the profile identity: with `α_j = 1` and `α_i = (r-1)/(n-1)` for
`i ≠ j`, the energy formula `E = (n-1)/(n·(n-r)²) · ∑_{p<q} (α_p - α_q)²` simplifies to `1/n`.
For `r = 1` the proof counts directly the `2(n - 1)` directed transitions that change the
dictator. -/
lemma _root_.Slice.UniqueTester.energy_dictator_exact
    (hr : 0 < r) (hrn : r < n)
    (j : Fin n) :
    energy (dictator (n := n) (r := r) j) = (1 : ℝ) / n := by
  by_cases h1r : 1 < r
  · -- case `1 < r`: the profile identity for dictators
    let U : Finset (Slice n r) :=
      (Finset.univ : Finset (Slice n r)).filter (fun S => j ∈ S.1)
    have h_eqU : dictator (n := n) (r := r) j = indicator U := by
      ext S; unfold dictator indicator; simp [U]
    have ⟨h_energy, _⟩ := profileIdentity_dictator h1r hrn j
    simpa [h_eqU] using h_energy

  · -- case `r = 1`: direct computation
    have hr1 : r = 1 := le_antisymm (le_of_not_gt h1r) (Nat.succ_le_of_lt hr)
    have hden_ne :
      (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) ≠ 0 := by
      have hpos := energy_denom_pos (by simp [hr1]) hrn
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have : (0 : ℝ) < (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by
        calc (0 : ℝ) < 2 * ((Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ)) := mul_pos h2pos hpos
          _ = 2 * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by ring
      exact ne_of_gt this
    rw [energy_eq_of_denom_ne_zero _ hden_ne]
    -- For `r = 1`, slices are singletons `{i}`. From `{j}`, all `n - 1` transitions flip the
    -- dictator; from `{i}` with `i ≠ j`, only the move to `{j}` does. So `edgeSum = 2(n - 1)`.
    have hedge :
      edgeSum (dictator (n := n) (r := r) j) = (2 : ℝ) * (n - 1) := by

      unfold edgeSum
      -- For `r = 1`, every slice is `{i}` for a unique `i`.
      have hslice_singleton : ∀ S : Slice n r, ∃! i : Fin n, S.val = {i} := by
        intro S
        have hcard : S.val.card = r := Slice.card_coe S
        have hcard1 : S.val.card = 1 := by simp only [hr1] at hcard; exact hcard
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
        use i
        constructor
        · exact hi
        · intro i' hi'
          have heq : ({i} : Finset (Fin n)) = {i'} := hi.symm.trans hi'
          exact Finset.singleton_inj.mp heq.symm

      classical

      let elem : Slice n r → Fin n := fun S => (hslice_singleton S).choose
      have helem : ∀ S : Slice n r, S.val = {elem S} := by
        intro S
        exact (hslice_singleton S).choose_spec.1

      have split : Finset.univ = Finset.filter (fun S : Slice n r => j ∈ S.val) Finset.univ ∪
                                 Finset.filter (fun S : Slice n r => j ∉ S.val) Finset.univ := by
        ext S
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto

      -- The filter for j ∈ S.val contains exactly one slice (the one with elem S = j)
      have hj_slice : ∃! S : Slice n r, j ∈ S.val := by
        have hex : ∃ S : Slice n r, S.val = {j} := by
          have hcard : ({j} : Finset (Fin n)).card = 1 := Finset.card_singleton j
          have heq : (1 : ℕ) = r := hr1.symm
          have hcard_r : ({j} : Finset (Fin n)).card = r := hcard.trans heq
          use ⟨{j}, hcard_r⟩
        obtain ⟨S, hS⟩ := hex
        use S
        constructor
        · simp only [hS, Finset.mem_singleton_self]
        · intro S' hS'
          have helem_S : S.val = {elem S} := helem S
          have helem_S' : S'.val = {elem S'} := helem S'
          rw [hS] at helem_S
          have helemS_eq_j : elem S = j := Finset.singleton_inj.mp helem_S.symm
          rw [helem_S'] at hS'
          have helemS'_eq_j : elem S' = j := by
            simp only [Finset.mem_singleton] at hS'
            exact hS'.symm
          have : S'.val = {j} := by rw [helem_S', helemS'_eq_j]
          exact Subtype.ext (hS ▸ this)


      let S_j : Slice n r := hj_slice.choose
      have hS_j : S_j.val = {j} := by
        have h1 : j ∈ S_j.val := hj_slice.choose_spec.1
        have h2 : S_j.val = {elem S_j} := helem S_j
        rw [h2] at h1
        simp only [Finset.mem_singleton] at h1
        rw [h2, h1]

      -- For S_j: dictator j S_j = 1
      have hdict_Sj : dictator j S_j = 1 := by
        unfold dictator
        simp only [hS_j, Finset.mem_singleton_self, ↓reduceIte]

      -- For any other slice S with S ≠ S_j: dictator j S = 0
      have hdict_other : ∀ S : Slice n r, S ≠ S_j → dictator j S = 0 := by
        intro S hneq
        unfold dictator
        by_cases h : j ∈ S.val
        · have : S = S_j := hj_slice.choose_spec.2 S h
          exact absurd this hneq
        · simp only [h, ↓reduceIte]

      -- When r=1, transitions from {i} are (i,k) for all k ≠ i, n-1 of them
      have htrans_card : (transitions S_j).card = n - 1 := by
        rw [card_transitions]
        simp only [hr1]
        ring

      -- Each transition from S_j flips dictator from 1 to 0
      have hcontrib_Sj :
        (transitions S_j).attach.sum (fun ab =>
          (dictator j S_j - dictator j (step S_j ab.1.1 ab.1.2 ab.2))^2) = n - 1 := by
        have : ∀ ab : {x // x ∈ transitions S_j},
          (dictator j S_j - dictator j (step S_j ab.1.1 ab.1.2 ab.2))^2 = 1 := by
          intro ⟨⟨a, b⟩, hab⟩
          have ha : a ∈ S_j.val := by simp [mem_transitions] at hab; exact hab.1
          have hb : b ∉ S_j.val := by simp [mem_transitions] at hab; exact hab.2
          rw [hS_j] at ha hb
          simp only [Finset.mem_singleton] at ha
          simp only [Finset.mem_singleton] at hb
          have hstep_neq : step S_j a b hab ≠ S_j := by
            intro heq
            have : b ∈ (step S_j a b hab).val := by
              unfold step
              classical
              rw [Slice.swap]
              exact Finset.mem_insert_self b _
            rw [heq] at this
            rw [hS_j] at this
            simp only [Finset.mem_singleton] at this
            exact hb this
          have : dictator j (step S_j a b hab) = 0 := hdict_other _ hstep_neq
          rw [hdict_Sj, this]
          norm_num
        simp only [this, Finset.sum_const, Finset.card_attach, htrans_card, nsmul_eq_mul]
        have hn1 : (1 : ℕ) ≤ n := by omega
        simp only [Nat.cast_sub hn1]
        ring



      -- There are n slices total when r=1 (one for each element of Fin n)
      have hcard_slices : Fintype.card (Slice n r) = n := by
        rw [Slice.card, hr1, Nat.choose_one_right]

      -- The n-1 slices other than S_j
      have hcard_others : (Finset.filter (fun S => S ≠ S_j) Finset.univ).card = n - 1 := by
        have : Finset.univ = {S_j} ∪ Finset.filter (fun S => S ≠ S_j) Finset.univ := by
          ext S
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
                     Finset.mem_univ, true_and]
          by_cases h : S = S_j
          · simp [h]
          · simp [h]
        have disj : Disjoint ({S_j} : Finset (Slice n r))
                              (Finset.filter (fun S => S ≠ S_j) Finset.univ) := by
          simp [Finset.disjoint_singleton_left]
        have : Fintype.card (Slice n r) = ({S_j} : Finset (Slice n r)).card +
                (Finset.filter (fun S => S ≠ S_j) Finset.univ).card := by
          rw [← Finset.card_union_of_disjoint disj, ← this, Finset.card_univ]
        rw [hcard_slices, Finset.card_singleton] at this
        omega

      -- Each slice S ≠ S_j contributes exactly 1 to the sum
      have hcontrib_one : ∀ S : Slice n r, S ≠ S_j →
        ∑ ab ∈ (transitions S).attach,
          (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2 = 1 := by
        intro S hS_neq
        have hdict_S : dictator j S = 0 := hdict_other S hS_neq
        have hS_elem : S.val = {elem S} := helem S
        have helemS_ne_j : elem S ≠ j := by
          intro heq
          have : S.val = {j} := by rw [hS_elem, heq]
          have : S = S_j := Subtype.ext (hS_j ▸ this)
          exact hS_neq this

        -- The transition (elem S, j) is in transitions S and goes to S_j
        have hab_mem : (elem S, j) ∈ transitions S := by
          rw [mem_transitions, hS_elem]
          constructor
          · exact Finset.mem_singleton_self (elem S)
          · simp only [Finset.mem_singleton]
            exact helemS_ne_j.symm

        have hstep_to_Sj : step S (elem S) j hab_mem = S_j := by
          unfold step
          classical
          apply Subtype.ext
          simp only [Slice.swap, hS_elem, hS_j]
          have herase : ({elem S} : Finset (Fin n)).erase (elem S) = ∅ := by simp
          simp only [herase]
          rfl

        have hcontrib_ab : (dictator j S - dictator j (step S (elem S) j hab_mem))^2 = 1 := by
          rw [hdict_S, hstep_to_Sj, hdict_Sj]
          norm_num

        -- All other transitions contribute 0
        have hother_zero : ∀ ab : {x // x ∈ transitions S},
          ab.1 ≠ (elem S, j) →
          (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2 = 0 := by
          intro ⟨⟨a, b⟩, hab⟩ hneq
          have ha_mem : a ∈ S.val := by
            have := mem_transitions.mp hab
            exact this.1
          have hb_nmem : b ∉ S.val := by
            have := mem_transitions.mp hab
            exact this.2
          rw [hS_elem] at ha_mem
          have ha : a = elem S := Finset.mem_singleton.mp ha_mem
          have hb_ne_j : b ≠ j := by
            intro heq
            have : (a, b) = (elem S, j) := by rw [ha, heq]
            exact hneq this
          have hj_nmem : j ∉ (step S a b hab).val := by
            unfold step
            classical
            simp only [Slice.swap, ha, hS_elem]
            have herase : ({elem S} : Finset (Fin n)).erase (elem S) = ∅ := by simp
            rw [herase, Finset.insert_empty]
            simp only [Finset.mem_singleton]
            exact hb_ne_j.symm
          have : dictator j (step S a b hab) = 0 := by
            unfold dictator
            simp only [hj_nmem, ↓reduceIte]
          rw [hdict_S, this]
          norm_num

        -- Sum = 1 from the unique transition, 0 from all others
        let ab_Sj : {x // x ∈ transitions S} := ⟨(elem S, j), hab_mem⟩
        have hunion : (transitions S).attach = {ab_Sj} ∪
                (Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach) := by
          ext ⟨ab, hab'⟩
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
                     Finset.mem_attach, true_and]
          by_cases h : ab = (elem S, j)
          · simp [h, ab_Sj]
          · simp [h, ab_Sj]

        have hdisj : Disjoint ({ab_Sj} : Finset _)
                              (Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach) := by
          simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_attach,
                     true_and, not_not, ab_Sj]

        calc ∑ ab ∈ (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2
            = ∑ ab ∈ {ab_Sj} ∪
                      Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2 := by
                rw [← hunion]
          _ = (∑ ab ∈ {ab_Sj},
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) +
              (∑ ab ∈ Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) := by
                rw [Finset.sum_union hdisj]
          _ = (dictator j S - dictator j (step S ab_Sj.1.1 ab_Sj.1.2 ab_Sj.2))^2 +
              (∑ ab ∈ Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) := by
                simp only [Finset.sum_singleton]
          _ = (dictator j S - dictator j (step S (elem S) j hab_mem))^2 +
              (∑ ab ∈ Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) := by
                simp only [ab_Sj]
          _ = 1 + (∑ ab ∈ Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) := by
                rw [hcontrib_ab]
          _ = 1 + (∑ ab ∈ Finset.filter (fun ab => ab.1 ≠ (elem S, j)) (transitions S).attach,
                (0 : ℝ)) := by
                congr 1
                apply Finset.sum_congr rfl
                intro ab hab
                simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hab
                exact hother_zero ab hab
          _ = 1 + 0 := by simp
          _ = 1 := by ring

      have hsum_others :
        ∑ S ∈ Finset.filter (fun S => S ≠ S_j) Finset.univ,
          ∑ ab ∈ (transitions S).attach,
            (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2 = n - 1 := by
        have step1 : ∑ S ∈ Finset.filter (fun S => S ≠ S_j) Finset.univ,
                ∑ ab ∈ (transitions S).attach,
                  (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2
            = ∑ S ∈ Finset.filter (fun S => S ≠ S_j) Finset.univ, (1 : ℝ) := by
                apply Finset.sum_congr rfl
                intro S hS
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
                exact hcontrib_one S hS
        have step2 : ∑ S ∈ Finset.filter (fun S => S ≠ S_j) Finset.univ, (1 : ℝ)
            = (Finset.filter (fun S => S ≠ S_j) Finset.univ).card := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [step1, step2, hcard_others]
        have hn1 : (1 : ℕ) ≤ n := by omega
        simp only [Nat.cast_sub hn1]
        norm_num

      have hunion : (Finset.univ : Finset (Slice n r)) =
                    {S_j} ∪ Finset.filter (fun S => S ≠ S_j) Finset.univ := by
        ext S
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
                   Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint ({S_j} : Finset (Slice n r))
                            (Finset.filter (fun S => S ≠ S_j) Finset.univ) := by
        simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ,
                   true_and, not_not]
      calc ∑ S, ∑ ab ∈ (transitions S).attach,
              (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2
          = ∑ S ∈ {S_j} ∪ Finset.filter (fun S => S ≠ S_j) Finset.univ,
              ∑ ab ∈ (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2 := by
              rw [← hunion]
        _ = (∑ S ∈ {S_j}, ∑ ab ∈ (transitions S).attach,
              (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) +
            (∑ S ∈ Finset.filter (fun S => S ≠ S_j) Finset.univ,
              ∑ ab ∈ (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) := by
              rw [Finset.sum_union hdisj]
        _ = (∑ ab ∈ (transitions S_j).attach,
              (dictator j S_j - dictator j (step S_j ab.1.1 ab.1.2 ab.2))^2) +
            (∑ S ∈ Finset.filter (fun S => S ≠ S_j) Finset.univ,
              ∑ ab ∈ (transitions S).attach,
                (dictator j S - dictator j (step S ab.1.1 ab.1.2 ab.2))^2) := by
              simp only [Finset.sum_singleton]
        _ = ((n : ℝ) - 1) + ((n : ℝ) - 1) := by rw [hcontrib_Sj, hsum_others]
        _ = 2 * ((n : ℝ) - 1) := by ring
    -- Denominator with r=1 simplifies to 2 * n * (n-1).
    have hden_simp :
      (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)
        = 2 * (n : ℝ) * (n - 1 : ℝ) := by
      have hΩ : (Fintype.card (Slice n r) : ℝ) = n := by
        rw [Slice.card]
        simp only [hr1, Nat.choose_one_right]
      calc (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)
          = 2 * (n : ℝ) * (1 * ((n : ℝ) - 1)) := by rw [hΩ]; simp [hr1]
        _ = 2 * (n : ℝ) * (n - 1) := by ring
    -- Conclude: energy = [2(n-1)] / [2 n (n-1)] = 1/n.
    have hfinal : (2 : ℝ) * (n - 1 : ℝ) / (2 * (n : ℝ) * (n - 1 : ℝ)) = (1 : ℝ) / n := by
      have hn_pos : (0 : ℕ) < n := by omega
      have hnpos : (n : ℝ) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
      have hn1_pos : (0 : ℕ) < n - 1 := by omega
      have hnm1pos : ((n : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega : 1 < n)
        linarith
      field_simp [hnpos, hnm1pos]
    rw [hedge, hden_simp, hfinal]

/-- `edgeSum (c · f) = c² · edgeSum f`. -/
lemma _root_.Slice.UniqueTester.edgeSum_smul (c : ℝ) (f : Slice n r → ℝ) :
    edgeSum (fun S => c * f S) = c^2 * edgeSum f := by
  unfold edgeSum
  rw [Finset.mul_sum]
  congr 1
  ext S
  rw [Finset.mul_sum]
  congr 1
  ext ⟨⟨a, b⟩, hab⟩
  ring

/-- `energy (c · f) = c² · energy f`. -/
lemma _root_.Slice.UniqueTester.energy_smul (hr : 0 < r) (hrn : r < n) (c : ℝ) (f : Slice n r → ℝ) :
    energy (fun S => c * f S) = c^2 * energy f := by
  have h_denom_ne := energy_denom_ne_zero hr hrn
  rw [energy_eq_of_denom_ne_zero _ h_denom_ne, energy_eq_of_denom_ne_zero f h_denom_ne]
  rw [edgeSum_smul]
  ring

/--
Energy of the aligned star: for `0 < θ < 1`, `0 < γ < 1` and `0 < μ < 1` with `μ ≥ 1 - γ`,
there is `C > 0` with `energy (alignedStar μ j θ) ≤ C γ² / n`.

With `λ = (μ - θ)/(1 - θ)`, the star is `λ + (1 - λ) Dict_j`, so its energy is
`(1 - λ)² E(Dict_j)`, and `1 - λ = (1 - μ)/(1 - θ) ≤ γ/(1 - θ)`. The proof takes
`C = C_dict / (1 - θ)²` with `C_dict` from `energy_dictator`. As there, `C` is chosen after all
the parameters.
-/
lemma _root_.Slice.UniqueTester.energy_aligned_star
    (hr : 0 < r) (hrn : r < n)
    (μ : ℝ) (hμ : 0 < μ ∧ μ < 1)
    (γ : ℝ) (hγ : 0 < γ ∧ γ < 1)
    (h_high_mean : μ ≥ 1 - γ)
    (j : Fin n)
    (θ : ℝ) (hθ_bounds : 0 < θ ∧ θ < 1) :
    ∃ (C_θ : ℝ), 0 < C_θ ∧
      energy (alignedStar (n := n) (r := r) μ j θ) ≤ C_θ * γ^2 / n := by
  let lambda := (μ - θ) / (1 - θ)
  let one_minus_lambda := 1 - lambda

  -- `alignedStar = λ + (1 - λ) · Dict_j`.
  have h_star_def : alignedStar (n := n) (r := r) μ j θ =
                     fun (S : Slice n r) => lambda + one_minus_lambda * dictator (n := n) (r := r) j S := by
    ext S
    unfold alignedStar lambda one_minus_lambda
    ring

  -- Adding a constant does not change the energy.
  have h_energy_const : energy (alignedStar (n := n) (r := r) μ j θ) =
                         energy (fun S => one_minus_lambda * dictator (n := n) (r := r) j S) := by
    rw [h_star_def]
    rw [← energy_add_const hr hrn (fun S => one_minus_lambda * dictator (n := n) (r := r) j S) lambda]
    congr 1
    ext S
    ring

  -- `energy (c · f) = c² · energy f`.
  have h_energy_scale : energy (fun S => one_minus_lambda * dictator (n := n) (r := r) j S) =
                        one_minus_lambda^2 * energy (dictator (n := n) (r := r) j) := by
    exact energy_smul hr hrn one_minus_lambda (dictator (n := n) (r := r) j)

  obtain ⟨C_dict, hC_dict_pos, h_dict_energy⟩ := energy_dictator hr hrn j

  -- `1 - λ = (1 - μ)/(1 - θ)`.
  have h_one_minus_lambda_def : one_minus_lambda = (1 - μ) / (1 - θ) := by
    unfold one_minus_lambda lambda
    have h_theta_ne_one : (1 : ℝ) - θ ≠ 0 := by linarith [hθ_bounds.2]
    field_simp [h_theta_ne_one]
    ring

  have h_one_minus_mu_bound : 1 - μ ≤ γ := by linarith

  have h_bound_one_minus_lambda : one_minus_lambda ≤ γ / (1 - θ) := by
    rw [h_one_minus_lambda_def]
    apply div_le_div_of_nonneg_right h_one_minus_mu_bound
    linarith [hθ_bounds.2]

  have h_one_minus_lambda_nonneg : 0 ≤ one_minus_lambda := by
    rw [h_one_minus_lambda_def]
    apply div_nonneg
    · linarith [hμ.2]
    · linarith [hθ_bounds.2]

  -- Take `C = C_dict / (1 - θ)²`.
  use C_dict / (1 - θ)^2
  constructor
  · apply div_pos
    · exact hC_dict_pos
    · apply sq_pos_of_ne_zero
      linarith [hθ_bounds.2]

  calc energy (alignedStar (n := n) (r := r) μ j θ)
      = one_minus_lambda^2 * energy (dictator (n := n) (r := r) j) := by
          rw [h_energy_const, h_energy_scale]
    _ ≤ one_minus_lambda^2 * (C_dict / n) := by
          apply mul_le_mul_of_nonneg_left h_dict_energy
          exact sq_nonneg one_minus_lambda
    _ ≤ (γ / (1 - θ))^2 * (C_dict / n) := by
          apply mul_le_mul_of_nonneg_right
          · have h_abs_bound : |one_minus_lambda| ≤ |γ / (1 - θ)| := by
              calc |one_minus_lambda|
                  = one_minus_lambda := abs_of_nonneg h_one_minus_lambda_nonneg
                _ ≤ γ / (1 - θ) := h_bound_one_minus_lambda
                _ = |γ / (1 - θ)| := by
                    symm
                    apply abs_of_nonneg
                    apply div_nonneg
                    · linarith [hγ.1]
                    · linarith [hθ_bounds.2]
            exact sq_le_sq.mpr h_abs_bound
          · apply div_nonneg
            · exact le_of_lt hC_dict_pos
            · exact Nat.cast_nonneg n
    _ = γ^2 / (1 - θ)^2 * (C_dict / n) := by
          rw [div_pow]
    _ = C_dict / (1 - θ)^2 * γ^2 / n := by
          ring

/--
The sums `∑ᵢ (1 - βᵢ)` and `∑ᵢ (1 - αᵢ)` agree, where `αᵢ = conditionalMean g i` and
`βᵢ = E[g · 1_{i ∉ S}] / ((n - r)/n)` is the conditional mean of `g` given `i ∉ S`. Both equal
`n - n · E[g]`, by `sum_conditionalMean` and `sum_conditionalMeanOut`. The arguments `_θ`,
`_hθ` are not used.
-/
lemma _root_.Slice.UniqueTester.sum_one_minus_beta_eq_sum_one_minus_alpha
    (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ)
    (_θ : ℝ) (_hθ : _θ = r / n) :
    ∑ i : Fin n, (1 - avg (fun S : Slice n r => if i ∉ S.val then g S else 0) / ((n - r) / n)) =
    ∑ i : Fin n, (1 - conditionalMean g i) := by
  have h_sum_alpha := sum_conditionalMean hr hrn g
  have h_sum_beta := sum_conditionalMeanOut hr hrn g

  calc ∑ i : Fin n, (1 - avg (fun S : Slice n r => if i ∉ S.val then g S else 0) / ((n - r) / n))
      = ∑ i : Fin n, (1 : ℝ) - ∑ i : Fin n, (avg (fun S : Slice n r => if i ∉ S.val then g S else 0) / ((n - r) / n)) := by
        rw [← Finset.sum_sub_distrib]
    _ = n - ∑ i : Fin n, (avg (fun S : Slice n r => if i ∉ S.val then g S else 0) / ((n - r) / n)) := by
        simp [Finset.sum_const, Fintype.card_fin]
    _ = n - n * avg g := by rw [h_sum_beta]
    _ = ∑ i : Fin n, (1 : ℝ) - ∑ i : Fin n, conditionalMean g i := by
        rw [h_sum_alpha]
        simp [Finset.sum_const, Fintype.card_fin]
    _ = ∑ i : Fin n, (1 - conditionalMean g i) := by
        rw [Finset.sum_sub_distrib]


/--
Energy decomposition by coordinate fibers: for `1 < r` and `r + 1 < n`,
  `E(g) = (1/n) · ∑ᵢ (E_i^in + E_i^out)`,
where `E_i^in` and `E_i^out` are given by the hypotheses `h_E_i_in`, `h_E_i_out`:
- `E_i^in` is the energy on the fiber `{S : i ∈ S}` under the transitions that do not remove
  `i` (the Johnson walk on `J(n-1, r-1)`);
- `E_i^out` is the energy on the fiber `{S : i ∉ S}` under the transitions that do not add `i`
  (the Johnson walk on `J(n-1, r)`).

Proof: each transition `(S, a, b)` lies in `r - 1` in-fibers (`i ∈ S`, `i ≠ a`), each with
weight `1/(2(r-1)(n-r))`, and in `n - r - 1` out-fibers (`i ∉ S`, `i ≠ b`), each with weight
`1/(2r(n-r-1))`. Its total weight is
  `(r-1) · 1/(2(r-1)(n-r)) + (n-r-1) · 1/(2r(n-r-1)) = 1/(2(n-r)) + 1/(2r) = n/(2r(n-r))`,
which is `n` times its weight `1/(2r(n-r))` in the global energy.
-/
lemma _root_.Slice.UniqueTester.energy_decomposition_by_fibers
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ)
    (E_i_in : Fin n → ℝ)
    (E_i_out : Fin n → ℝ)
    (h_E_i_in : ∀ i, E_i_in i = (1/2) * avg (fun S : Slice n r =>
      if i ∈ S.val then
        (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.1 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0))
      else 0))
    (h_E_i_out : ∀ i, E_i_out i = (1/2) * avg (fun S : Slice n r =>
      if i ∉ S.val then
        (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.2 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0))
      else 0)) :
    energy g = (1/n) * ∑ i : Fin n, (E_i_in i + E_i_out i) := by

  have hr_pos : 0 < r := by omega
  have hrn_lt : r < n := by omega
  have h_denom_ne_zero := energy_denom_ne_zero hr_pos hrn_lt

  rw [energy_eq_of_denom_ne_zero g h_denom_ne_zero]


  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this

  suffices h_key : ∑ i : Fin n, (E_i_in i + E_i_out i) =
      (n : ℝ) * (edgeSum g / ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ))))) by
    rw [h_key]
    field_simp [hn_pos.ne']







  have hr_cast : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hnr_cast : (0 : ℝ) < n - r := by
    exact sub_pos.mpr (by exact_mod_cast hrn_lt)
  have hr_minus_1_cast : (0 : ℝ) < (r : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    linarith
  have hnr_minus_1_cast : (0 : ℝ) < (n : ℝ) - (r : ℝ) - 1 := by
    have h1 : (r : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hrn
    linarith

  -- For each `S`, the sum over `i` is `n` times the contribution of `S` to the energy.
  have h_per_slice : ∀ S : Slice n r,
      ∑ i : Fin n, ((1/2) * (if i ∈ S.val then
          (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              if ab.1.1 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
        else 0) +
        (1/2) * (if i ∉ S.val then
          (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              if ab.1.2 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
        else 0)) =
      (n : ℝ) * (1/2) * (1 / ((r : ℝ) * (n - r : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
    intro S

    simp only [Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]

    -- In-fiber and out-fiber contributions.
    have h_in : ∑ i : Fin n, (if i ∈ S.val then
          (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              if ab.1.1 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
        else 0) =
      (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1.1 ≠ i)).card *
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
      calc ∑ i : Fin n, (if i ∈ S.val then
            (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.1 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0)
          = ∑ i ∈ S.val,
            (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.1 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0)) := by
            rw [← Finset.sum_filter]
            apply Finset.sum_congr
            · simp
            · intros; rfl
        _ = (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              ∑ i ∈ S.val, ((transitions S).attach.sum (fun ab =>
                if ab.1.1 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0)) := by
            rw [← Finset.mul_sum]
        _ = (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              (∑ ab ∈ (transitions S).attach,
                (Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1.1 ≠ i)).card *
                  (have hmem : ab.1 ∈ transitions S := ab.2
                   (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
            congr 1
            calc ∑ i ∈ S.val, ((transitions S).attach.sum (fun ab =>
              if ab.1.1 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
          = ∑ ab ∈ (transitions S).attach, ∑ i ∈ S.val,
              (if ab.1.1 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0) := by rw [Finset.sum_comm]
        _ = ∑ ab ∈ (transitions S).attach,
              (have hmem : ab.1 ∈ transitions S := ab.2
               (Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1.1 ≠ i)).card *
                 (g S - g (step S ab.1.1 ab.1.2 hmem))^2) := by
          apply Finset.sum_congr rfl
          intro ab hab
          have hmem : ab.1 ∈ transitions S := ab.2
          calc ∑ i ∈ S.val, (if ab.1.1 ≠ i then (g S - g (step S ab.1.1 ab.1.2 hmem))^2 else 0)
              = ∑ i ∈ S.val.filter (fun i => ab.1.1 ≠ i),
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2 := by
                rw [← Finset.sum_filter]
            _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1.1 ≠ i),
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2 := by
                apply Finset.sum_congr
                · ext i
                  simp [Finset.mem_filter]
                · intros; rfl
            _ = (Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1.1 ≠ i)).card *
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2 := by
                rw [Finset.sum_const]
                simp

    have h_out : ∑ i : Fin n, (if i ∉ S.val then
          (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              if ab.1.2 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
        else 0) =
      (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (Finset.univ.filter (fun i => i ∉ S.val ∧ ab.1.2 ≠ i)).card *
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
      rw [← Finset.sum_filter]
      simp only
      rw [← Finset.mul_sum]
      congr 1
      calc ∑ i ∈ Finset.univ.filter (· ∉ S.val), ((transitions S).attach.sum (fun ab =>
              if ab.1.2 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
          = ∑ ab ∈ (transitions S).attach, ∑ i ∈ Finset.univ.filter (· ∉ S.val),
              (if ab.1.2 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0) := by
            rw [Finset.sum_comm]
        _ = ∑ ab ∈ (transitions S).attach,
              (have hmem : ab.1 ∈ transitions S := ab.2
               (Finset.univ.filter (fun i => i ∉ S.val ∧ ab.1.2 ≠ i)).card *
                 (g S - g (step S ab.1.1 ab.1.2 hmem))^2) := by
          apply Finset.sum_congr rfl
          intro ab hab
          have hmem : ab.1 ∈ transitions S := ab.2
          calc ∑ i ∈ Finset.univ.filter (· ∉ S.val), (if ab.1.2 ≠ i then (g S - g (step S ab.1.1 ab.1.2 hmem))^2 else 0)
              = ∑ i ∈ (Finset.univ.filter (· ∉ S.val)).filter (fun i => ab.1.2 ≠ i),
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2 := by
                rw [← Finset.sum_filter]
            _ = ∑ i ∈ Finset.univ.filter (fun i => i ∉ S.val ∧ ab.1.2 ≠ i),
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2 := by
                apply Finset.sum_congr
                · ext i
                  simp [Finset.mem_filter]
                · intros; rfl
            _ = (Finset.univ.filter (fun i => i ∉ S.val ∧ ab.1.2 ≠ i)).card *
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2 := by
                rw [Finset.sum_const]
                simp

    rw [h_in, h_out]

    -- Each transition from `S` lies in `r - 1` in-fibers and `n - r - 1` out-fibers.
    simp only

    have h_card_in : ∀ ab ∈ transitions S,
        (Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1 ≠ i)).card = r - 1 := by
      intro ab hab
      have ha : ab.1 ∈ S.val := (mem_transitions.mp hab).1
      have h_eq : (Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1 ≠ i)) =
                  (Finset.univ.filter (fun i => i ∈ S.val ∧ i ≠ ab.1)) := by
        ext i
        simp [ne_comm]
      rw [h_eq]
      exact card_filter_in_ne S ab.1 ha

    have h_card_out : ∀ ab ∈ transitions S,
        (Finset.univ.filter (fun i => i ∉ S.val ∧ ab.2 ≠ i)).card = n - r - 1 := by
      intro ab hab
      have hb : ab.2 ∉ S.val := (mem_transitions.mp hab).2
      have h_eq : (Finset.univ.filter (fun i => i ∉ S.val ∧ ab.2 ≠ i)) =
                  (Finset.univ.filter (fun i => i ∉ S.val ∧ i ≠ ab.2)) := by
        ext i
        simp [ne_comm]
      rw [h_eq]
      exact card_filter_out_ne S ab.2 hb

    have h_in_rewrite : (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (Finset.univ.filter (fun i => i ∈ S.val ∧ ab.1.1 ≠ i)).card *
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) =
      (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (r - 1) * (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro ab hab
      have h_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        have : 1 < r := hr
        have h_le : 1 ≤ r := Nat.le_of_lt this
        simp [Nat.cast_sub h_le]
      rw [h_card_in ab.1 ab.2, h_cast]

    have h_out_rewrite : (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (Finset.univ.filter (fun i => i ∉ S.val ∧ ab.1.2 ≠ i)).card *
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) =
      (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (n - r - 1) * (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro ab hab
      have h_cast : ((n - r - 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - 1 := by
        have h1 : r + 1 < n := hrn
        have h2 : r + 1 ≤ n := Nat.le_of_lt h1
        have h4 : n - r - 1 = n - (r + 1) := by omega
        rw [h4, Nat.cast_sub h2, Nat.cast_add]
        ring
      rw [h_card_out ab.1 ab.2, h_cast]

    rw [h_in_rewrite, h_out_rewrite]

    -- `(r-1) · 1/((r-1)(n-r)) = 1/(n-r)` and `(n-r-1) · 1/(r(n-r-1)) = 1/r`.
    simp only

    have h_simpl_in : (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
        ∑ ab ∈ (transitions S).attach,
          (r - 1) * (have hmem : ab.1 ∈ transitions S := ab.2
                     (g S - g (step S ab.1.1 ab.1.2 hmem))^2) =
      (1 / (n - r : ℝ)) *
        ∑ ab ∈ (transitions S).attach,
          (have hmem : ab.1 ∈ transitions S := ab.2
           (g S - g (step S ab.1.1 ab.1.2 hmem))^2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      ext ab
      have hmem : ab.1 ∈ transitions S := ab.2
      field_simp [hr_minus_1_cast.ne', hnr_cast.ne']

    have h_simpl_out : (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
        ∑ ab ∈ (transitions S).attach,
          (n - r - 1) * (have hmem : ab.1 ∈ transitions S := ab.2
                         (g S - g (step S ab.1.1 ab.1.2 hmem))^2) =
      (1 / (r : ℝ)) *
        ∑ ab ∈ (transitions S).attach,
          (have hmem : ab.1 ∈ transitions S := ab.2
           (g S - g (step S ab.1.1 ab.1.2 hmem))^2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      ext ab
      have hmem : ab.1 ∈ transitions S := ab.2
      field_simp [hr_cast.ne', hnr_minus_1_cast.ne']

    rw [h_simpl_in, h_simpl_out]

    -- `1/(n-r) + 1/r = n/(r(n-r))`.
    have h_same_sum : ∀ S : Slice n r,
        (∑ ab ∈ (transitions S).attach,
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2) =
        (∑ ab ∈ (transitions S).attach,
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2) := fun _ => rfl

    conv_lhs =>
      arg 1
      arg 2
      rw [mul_comm]
    conv_lhs =>
      arg 2
      arg 2
      rw [mul_comm]

    ring_nf

    have h_goal : (1 / (n - r : ℝ)) + (1 / (r : ℝ)) = (n : ℝ) / ((r : ℝ) * (n - r : ℝ)) := by
      field_simp [hr_cast.ne', hnr_cast.ne']
      ring

    field_simp [hr_cast.ne', hnr_cast.ne']
    ring_nf


  -- The per-slice identity without the factors `1/2`.
  have h_sum_per_S : ∀ S : Slice n r,
      ∑ i : Fin n, (
        (if i ∈ S.val then
          (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              if ab.1.1 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
        else 0) +
        (if i ∉ S.val then
          (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              if ab.1.2 ≠ i then
                have hmem : ab.1 ∈ transitions S := ab.2
                (g S - g (step S ab.1.1 ab.1.2 hmem))^2
              else 0))
        else 0)) =
      (n : ℝ) * (1 / ((r : ℝ) * (n - r : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
    intro S
    have h_with_half := h_per_slice S
    calc ∑ i : Fin n, ((if i ∈ S.val then
              (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                ((transitions S).attach.sum (fun ab =>
                  if ab.1.1 ≠ i then
                    have hmem : ab.1 ∈ transitions S := ab.2
                    (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                  else 0))
            else 0) +
            (if i ∉ S.val then
              (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                ((transitions S).attach.sum (fun ab =>
                  if ab.1.2 ≠ i then
                    have hmem : ab.1 ∈ transitions S := ab.2
                    (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                  else 0))
            else 0))
        = ∑ i : Fin n, (2 * ((1/2) * (if i ∈ S.val then
              (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                ((transitions S).attach.sum (fun ab =>
                  if ab.1.1 ≠ i then
                    have hmem : ab.1 ∈ transitions S := ab.2
                    (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                  else 0))
            else 0) +
            (1/2) * (if i ∉ S.val then
              (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                ((transitions S).attach.sum (fun ab =>
                  if ab.1.2 ≠ i then
                    have hmem : ab.1 ∈ transitions S := ab.2
                    (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                  else 0))
            else 0))) := by
          congr 1
          ext i
          ring
      _ = 2 * ∑ i : Fin n, ((1/2) * (if i ∈ S.val then
              (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                ((transitions S).attach.sum (fun ab =>
                  if ab.1.1 ≠ i then
                    have hmem : ab.1 ∈ transitions S := ab.2
                    (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                  else 0))
            else 0) +
            (1/2) * (if i ∉ S.val then
              (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                ((transitions S).attach.sum (fun ab =>
                  if ab.1.2 ≠ i then
                    have hmem : ab.1 ∈ transitions S := ab.2
                    (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                  else 0))
            else 0)) := by
          rw [Finset.mul_sum]
      _ = 2 * ((n : ℝ) * (1/2) * (1 / ((r : ℝ) * (n - r : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2))) := by
          rw [h_with_half]
      _ = (n : ℝ) * (1 / ((r : ℝ) * (n - r : ℝ))) *
            ((transitions S).attach.sum (fun ab =>
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
          ring

  have step1 : ∑ i : Fin n, (E_i_in i + E_i_out i) =
      ∑ i : Fin n, ((1/2) * avg (fun S : Slice n r =>
          if i ∈ S.val then
            (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.1 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0) +
        (1/2) * avg (fun S : Slice n r =>
          if i ∉ S.val then
            (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.2 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0)) := by
    congr 1; ext i; simp only [h_E_i_in i, h_E_i_out i]

  rw [step1]
  simp only [avg]


  -- Pull out the factors `1/2` and combine the divisions.
  have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    have : (0 : ℕ) < Fintype.card (Slice n r) := card_slice_pos (Nat.le_of_lt hrn_lt)
    exact_mod_cast this

  have step2 : ∑ i : Fin n, ((1/2) * ((∑ S : Slice n r,
          if i ∈ S.val then
            (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.1 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0) / (Fintype.card (Slice n r) : ℝ)) +
        (1/2) * ((∑ S : Slice n r,
          if i ∉ S.val then
            (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.2 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0) / (Fintype.card (Slice n r) : ℝ))) =
      (1 / (2 * (Fintype.card (Slice n r) : ℝ))) *
        ∑ i : Fin n, (∑ S : Slice n r,
          ((if i ∈ S.val then
            (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.1 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0) +
          (if i ∉ S.val then
            (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.2 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0))) := by
    calc ∑ i : Fin n, ((1/2) * ((∑ S : Slice n r,
              if i ∈ S.val then
                (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.1 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0) / (Fintype.card (Slice n r) : ℝ)) +
            (1/2) * ((∑ S : Slice n r,
              if i ∉ S.val then
                (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.2 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0) / (Fintype.card (Slice n r) : ℝ)))
        = ∑ i : Fin n, ((1/2) / (Fintype.card (Slice n r) : ℝ) * (∑ S : Slice n r,
              if i ∈ S.val then
                (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.1 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0) +
            (1/2) / (Fintype.card (Slice n r) : ℝ) * (∑ S : Slice n r,
              if i ∉ S.val then
                (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.2 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0)) := by
          congr 1
          ext i
          ring
      _ = ∑ i : Fin n, ((1/2) / (Fintype.card (Slice n r) : ℝ)) * ((∑ S : Slice n r,
              if i ∈ S.val then
                (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.1 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0) +
            (∑ S : Slice n r,
              if i ∉ S.val then
                (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.2 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0)) := by
          congr 1
          ext i
          ring
      _ = ∑ i : Fin n, ((1 / (2 * (Fintype.card (Slice n r) : ℝ)))) * ((∑ S : Slice n r,
              if i ∈ S.val then
                (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.1 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0) +
            (∑ S : Slice n r,
              if i ∉ S.val then
                (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.2 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0)) := by
          congr 1
          ext i
          field_simp [h_card_pos.ne']
      _ = ∑ i : Fin n, ((1 / (2 * (Fintype.card (Slice n r) : ℝ)))) * (∑ S : Slice n r,
            ((if i ∈ S.val then
                (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.1 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0) +
            (if i ∉ S.val then
                (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.2 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0))) := by
          congr 1
          ext i
          rw [← Finset.sum_add_distrib]
      _ = (1 / (2 * (Fintype.card (Slice n r) : ℝ))) *
            ∑ i : Fin n, (∑ S : Slice n r,
            ((if i ∈ S.val then
                (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.1 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0) +
            (if i ∉ S.val then
                (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
                  ((transitions S).attach.sum (fun ab =>
                    if ab.1.2 ≠ i then
                      have hmem : ab.1 ∈ transitions S := ab.2
                      (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                    else 0))
              else 0))) := by
          rw [← Finset.mul_sum]

  rw [step2]

  -- Swap the sums over `i` and `S`.
  rw [Finset.sum_comm]

  -- Apply the per-slice identity.
  have step4 : ∑ S : Slice n r, ∑ i : Fin n,
        ((if i ∈ S.val then
            (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.1 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0) +
          (if i ∉ S.val then
            (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
              ((transitions S).attach.sum (fun ab =>
                if ab.1.2 ≠ i then
                  have hmem : ab.1 ∈ transitions S := ab.2
                  (g S - g (step S ab.1.1 ab.1.2 hmem))^2
                else 0))
          else 0)) =
      ∑ S : Slice n r, ((n : ℝ) * (1 / ((r : ℝ) * (n - r : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2))) := by
    congr 1
    ext S
    exact h_sum_per_S S

  rw [step4]

  -- Factor out `n/(r(n-r))` and recognise `edgeSum g`.
  have step5 : ∑ S : Slice n r, ((n : ℝ) * (1 / ((r : ℝ) * (n - r : ℝ))) *
        ((transitions S).attach.sum (fun ab =>
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2))) =
      (n : ℝ) * (1 / ((r : ℝ) * (n - r : ℝ))) * edgeSum g := by
    rw [← Finset.mul_sum, edgeSum]

  rw [step5]

  calc (1 / (2 * (Fintype.card (Slice n r) : ℝ))) * ((n : ℝ) * (1 / ((r : ℝ) * (n - r : ℝ))) * edgeSum g)
      = (n : ℝ) * ((1 / (2 * (Fintype.card (Slice n r) : ℝ))) * (1 / ((r : ℝ) * (n - r : ℝ))) * edgeSum g) := by
        ring
    _ = (n : ℝ) * (edgeSum g / ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ))))) := by
        field_simp [h_card_pos.ne', hr_cast.ne', hnr_cast.ne']

end
noncomputable section

/-- The in-fiber term at `S` for coordinate `i`: if `i ∈ S`, the sum of `(g S - g S')²` over the
transitions `S → S'` that do not remove `i`, scaled by `1/((r-1)(n-r))`; otherwise `0`. -/
def _root_.Slice.UniqueTester.innerSumIn (g : Slice n r → ℝ) (i : Fin n) (S : Slice n r) : ℝ :=
  if i ∈ S.val then
    (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
      ((transitions S).attach.sum (fun ab =>
        if ab.1.1 ≠ i then
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2
        else 0))
  else 0

/-- The out-fiber term at `S` for coordinate `i`: if `i ∉ S`, the sum of `(g S - g S')²` over
the transitions `S → S'` that do not add `i`, scaled by `1/(r(n-r-1))`; otherwise `0`. -/
def _root_.Slice.UniqueTester.innerSumOut (g : Slice n r → ℝ) (i : Fin n) (S : Slice n r) : ℝ :=
  if i ∉ S.val then
    (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
      ((transitions S).attach.sum (fun ab =>
        if ab.1.2 ≠ i then
          have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2
        else 0))
  else 0

/-- The sum of `(g S - g S')²` over all transitions `S → S'` from `S`. -/
def _root_.Slice.UniqueTester.totalSqDiff (g : Slice n r → ℝ) (S : Slice n r) : ℝ :=
  (transitions S).attach.sum (fun ab =>
    have hmem : ab.1 ∈ transitions S := ab.2
    (g S - g (step S ab.1.1 ab.1.2 hmem))^2)

/--
The in-fiber terms at `S` sum to `(1/(n-r)) · totalSqDiff g S`: a transition `(a, b)` from `S`
is counted for the `r - 1` coordinates `i ∈ S` with `i ≠ a`.
-/
lemma _root_.Slice.UniqueTester.innerSumIn_total_count
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ) (S : Slice n r) :
    ∑ i : Fin n, innerSumIn g i S =
    (1 / (n - r : ℝ)) * totalSqDiff g S := by
  unfold innerSumIn totalSqDiff
  -- Only i ∈ S contribute (others are 0)
  have h_sum_eq : ∑ i : Fin n, (if i ∈ S.val then
        (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.1 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0))
      else 0) =
      (1 / ((r - 1) * (n - r))) *
        ∑ i ∈ S.val, (transitions S).attach.sum (fun ab =>
          if ab.1.1 ≠ i then
            have hmem : ab.1 ∈ transitions S := ab.2
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2
          else 0) := by
    trans (∑ i ∈ S.val, (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.1 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0)))
    · rw [← Finset.sum_filter]
      congr 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · rw [← Finset.mul_sum]
  rw [h_sum_eq]
  -- Interchange sums and count
  have h_count : ∑ i ∈ S.val, (transitions S).attach.sum (fun ab =>
          if ab.1.1 ≠ i then
            have hmem : ab.1 ∈ transitions S := ab.2
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2
          else 0) =
      (transitions S).attach.sum (fun ab =>
        (r - 1 : ℝ) * (have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ab hab
    have ha_mem : ab.1.1 ∈ S.val := by
      have : ab.1 ∈ transitions S := ab.2
      rw [mem_transitions] at this
      exact this.1
    -- There are exactly r-1 such i's
    trans (∑ i ∈ S.val, if ab.1.1 ≠ i then
      (have hmem : ab.1 ∈ transitions S := ab.2
       (g S - g (step S ab.1.1 ab.1.2 hmem))^2) else (0 : ℝ))
    · rfl
    trans (∑ i ∈ S.val.filter (· ≠ ab.1.1),
      (have hmem : ab.1 ∈ transitions S := ab.2
       (g S - g (step S ab.1.1 ab.1.2 hmem))^2))
    · rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ne_comm.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ne_comm.mp h2⟩⟩
    · have hcard : (S.val.filter (· ≠ ab.1.1)).card = r - 1 := by
        have h_insert : S.val = insert ab.1.1 (S.val.filter (· ≠ ab.1.1)) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro hi
            by_cases h : i = ab.1.1
            · left; exact h
            · right; exact ⟨hi, h⟩
          · intro h
            cases h with
            | inl heq => subst heq; exact ha_mem
            | inr hand => exact hand.1
        have h_card_eq : (insert ab.1.1 (S.val.filter (· ≠ ab.1.1))).card = S.val.card := by
          congr 1
          exact h_insert.symm
        rw [Finset.card_insert_of_notMem] at h_card_eq
        · rw [S.2] at h_card_eq
          omega
        · simp
      rw [Finset.sum_const, hcard]
      simp only [nsmul_eq_mul]
      congr 1
      have hr_pos : 1 ≤ r := Nat.one_le_of_lt hr
      rw [Nat.cast_sub hr_pos]
      norm_num
  rw [h_count, ← Finset.mul_sum]
  -- `(1/((r-1)(n-r))) · ((r-1) · s) = s/(n-r)`
  have hr_ne : (r : ℝ) - 1 ≠ 0 := by
    simp only [ne_eq, sub_eq_zero]
    norm_cast
    omega
  have hnr_ne : (n : ℝ) - r ≠ 0 := by
    simp only [ne_eq, sub_eq_zero]
    norm_cast
    omega
  conv_lhs => rw [← mul_assoc]
  congr 1
  calc (1 : ℝ) / ((r - 1) * (n - r)) * (r - 1)
      = (r - 1) / ((r - 1) * (n - r)) := by rw [div_mul_eq_mul_div, one_mul]
    _ = (r - 1) / ((n - r) * (r - 1)) := by rw [mul_comm]
    _ = 1 / (n - r) := by field_simp [hr_ne, hnr_ne]

/--
The out-fiber terms at `S` sum to `(1/r) · totalSqDiff g S`: a transition `(a, b)` from `S` is
counted for the `n - r - 1` coordinates `i ∉ S` with `i ≠ b`.
-/
lemma _root_.Slice.UniqueTester.innerSumOut_total_count
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ) (S : Slice n r) :
    ∑ i : Fin n, innerSumOut g i S =
    (1 / (r : ℝ)) * totalSqDiff g S := by
  unfold innerSumOut totalSqDiff
  -- Only i ∉ S contribute (others are 0)
  have h_sum_eq : ∑ i : Fin n, (if i ∉ S.val then
        (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.2 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0))
      else 0) =
      (1 / (r * (n - r - 1))) *
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (· ∉ S.val), (transitions S).attach.sum (fun ab =>
          if ab.1.2 ≠ i then
            have hmem : ab.1 ∈ transitions S := ab.2
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2
          else 0) := by
    trans (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (· ∉ S.val), (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.2 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0)))
    · rw [← Finset.sum_filter]
    · rw [← Finset.mul_sum]
  rw [h_sum_eq]
  -- Interchange sums and count
  have h_count : ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (· ∉ S.val), (transitions S).attach.sum (fun ab =>
          if ab.1.2 ≠ i then
            have hmem : ab.1 ∈ transitions S := ab.2
            (g S - g (step S ab.1.1 ab.1.2 hmem))^2
          else 0) =
      (transitions S).attach.sum (fun ab =>
        (n - r - 1 : ℝ) * (have hmem : ab.1 ∈ transitions S := ab.2
          (g S - g (step S ab.1.1 ab.1.2 hmem))^2)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ab hab
    have hb_nmem : ab.1.2 ∉ S.val := by
      have : ab.1 ∈ transitions S := ab.2
      rw [mem_transitions] at this
      exact this.2
    -- There are exactly n-r-1 such i's
    trans (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (· ∉ S.val), if ab.1.2 ≠ i then
      (have hmem : ab.1 ∈ transitions S := ab.2
       (g S - g (step S ab.1.1 ab.1.2 hmem))^2) else (0 : ℝ))
    · rfl
    trans (∑ i ∈ ((Finset.univ : Finset (Fin n)).filter (· ∉ S.val)).filter (· ≠ ab.1.2),
      (have hmem : ab.1 ∈ transitions S := ab.2
       (g S - g (step S ab.1.1 ab.1.2 hmem))^2))
    · rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ne_comm.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ne_comm.mp h2⟩⟩
    · have hcard : (((Finset.univ : Finset (Fin n)).filter (· ∉ S.val)).filter (· ≠ ab.1.2)).card = n - r - 1 := by
        have h_compl := Finset.card_compl (S.val)
        simp only [Fintype.card_fin] at h_compl
        have h_insert : (Finset.univ : Finset (Fin n)).filter (· ∉ S.val) =
            insert ab.1.2 (((Finset.univ : Finset (Fin n)).filter (· ∉ S.val)).filter (· ≠ ab.1.2)) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            by_cases h : i = ab.1.2
            · left; exact h
            · right; exact ⟨hi, h⟩
          · intro h
            cases h with
            | inl heq => subst heq; exact hb_nmem
            | inr hand => exact hand.1
        have h_card_eq : (insert ab.1.2 (((Finset.univ : Finset (Fin n)).filter (· ∉ S.val)).filter (· ≠ ab.1.2))).card =
            ((Finset.univ : Finset (Fin n)).filter (· ∉ S.val)).card := by
          congr 1
          exact h_insert.symm
        rw [Finset.card_insert_of_notMem] at h_card_eq
        · have h_compl_card : ((Finset.univ : Finset (Fin n)).filter (· ∉ S.val)).card = n - r := by
            have : ((Finset.univ : Finset (Fin n)).filter (· ∉ S.val)).card = Fintype.card (Fin n) - S.val.card := by
              rw [← Finset.card_compl]
              congr 1
              ext i
              simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [this, Fintype.card_fin, S.2]
          rw [h_compl_card] at h_card_eq
          omega
        · simp
      rw [Finset.sum_const, hcard]
      simp only [nsmul_eq_mul]
      congr 1
      have hr_le_n : r ≤ n := by omega
      have hnr_pos : 1 ≤ n - r := by omega
      have h_sub : n - r - 1 = (n - r : ℕ) - 1 := rfl
      have h_cast : ((n - r - 1 : ℕ) : ℝ) = (n - r : ℝ) - 1 := by
        rw [h_sub, Nat.cast_sub hnr_pos, Nat.cast_sub hr_le_n]
        norm_num
      rw [h_cast]
  rw [h_count, ← Finset.mul_sum]
  -- `(1/(r(n-r-1))) · ((n-r-1) · s) = s/r`
  have hr_ne : (r : ℝ) ≠ 0 := by
    norm_cast
    omega
  have hnr1_ne : (n : ℝ) - r - 1 ≠ 0 := by
    have h1 : r + 1 < n := hrn
    have h3 : 0 < n - (r + 1) := by omega
    have h4 : (n - (r + 1) : ℕ) ≠ 0 := by omega
    have h5 : ((n - (r + 1) : ℕ) : ℝ) ≠ 0 := by norm_cast
    have h6 : (n : ℝ) - r - 1 = ((n - (r + 1) : ℕ) : ℝ) := by
      have : r + 1 ≤ n := by omega
      rw [Nat.cast_sub this]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [h6]
    exact h5
  conv_lhs => rw [← mul_assoc]
  congr 1
  calc (1 : ℝ) / (r * (n - r - 1)) * (n - r - 1)
      = (n - r - 1) / (r * (n - r - 1)) := by rw [div_mul_eq_mul_div, one_mul]
    _ = (n - r - 1) / ((n - r - 1) * r) := by rw [mul_comm]
    _ = 1 / r := by field_simp [hr_ne, hnr1_ne]

/--
`∑ᵢ E[innerSumIn g i] = (r/(n-r)) · ∑ᵢ E[innerSumOut g i]`, from `innerSumIn_total_count` and
`innerSumOut_total_count`.
-/
lemma _root_.Slice.UniqueTester.fiber_sum_ratio
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ) :
    ∑ i : Fin n, avg (innerSumIn g i) =
    ((r : ℝ) / (n - r : ℝ)) * ∑ i : Fin n, avg (innerSumOut g i) := by
  unfold avg
  calc ∑ i, (∑ S, innerSumIn g i S) / Fintype.card (Slice n r)
      = (∑ i, ∑ S, innerSumIn g i S) / Fintype.card (Slice n r) := by rw [Finset.sum_div]
    _ = (∑ S, ∑ i, innerSumIn g i S) / Fintype.card (Slice n r) := by congr 1; rw [Finset.sum_comm]
    _ = (∑ S, (1 / (n - r : ℝ)) * totalSqDiff g S) / Fintype.card (Slice n r) := by
        congr 1; apply Finset.sum_congr rfl; intro S _; exact innerSumIn_total_count hr hrn g S
    _ = ((r / (n - r)) * ∑ S, (1 / (r : ℝ)) * totalSqDiff g S) / Fintype.card (Slice n r) := by
        congr 1
        have h_alg : ∀ S, (1 / (n - r : ℝ)) * totalSqDiff g S = (r / (n - r)) * ((1 / r) * totalSqDiff g S) := by
          intro S
          field_simp
        simp_rw [h_alg, ← Finset.mul_sum]
    _ = (r / (n - r)) * (∑ S, (1 / (r : ℝ)) * totalSqDiff g S) / Fintype.card (Slice n r) := by rw [mul_div_assoc]
    _ = (r / (n - r)) * (∑ S, ∑ i, innerSumOut g i S) / Fintype.card (Slice n r) := by
        congr 2; apply Finset.sum_congr rfl; intro S _; exact (innerSumOut_total_count hr hrn g S).symm
    _ = (r / (n - r)) * (∑ i, ∑ S, innerSumOut g i S) / Fintype.card (Slice n r) := by congr 2; rw [Finset.sum_comm]
    _ = (r / (n - r)) * ∑ i, (∑ S, innerSumOut g i S) / Fintype.card (Slice n r) := by rw [mul_div_assoc, ← Finset.sum_div]

/--
Ratio of the in-fiber to the out-fiber energy sums: if `E_i^in = (1/2) E[innerSumIn g i]` and
`E_i^out = (1/2) E[innerSumOut g i]`, then `∑ᵢ E_i^in = (r/(n-r)) · ∑ᵢ E_i^out`. A transition
`(S, a, b)` is counted for `r - 1` in-fiber coordinates and `n - r - 1` out-fiber coordinates
(`fiber_sum_ratio`).
-/
lemma _root_.Slice.UniqueTester.fiber_energy_ratio
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ)
    (E_i_in : Fin n → ℝ)
    (E_i_out : Fin n → ℝ)
    (h_E_i_in : ∀ i, E_i_in i = (1/2) * avg (innerSumIn g i))
    (h_E_i_out : ∀ i, E_i_out i = (1/2) * avg (innerSumOut g i)) :
    ∑ i : Fin n, E_i_in i = ((r : ℝ) / (n - r : ℝ)) * ∑ i : Fin n, E_i_out i := by
  simp_rw [h_E_i_in, h_E_i_out]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

  have h_core := fiber_sum_ratio hr hrn g

  rw [h_core]
  ring

/--
Averaged energy decomposition by coordinate fibers: for `1 < r`, `r + 1 < n`, and `E_i^in`,
`E_i^out` as in `energy_decomposition_by_fibers`,
  `E(g) = (1/2) · ((1/r) · ∑ᵢ E_i^in + (1/(n-r)) · ∑ᵢ E_i^out)`.

Proof: `energy_decomposition_by_fibers` gives `n · E(g) = ∑ᵢ E_i^in + ∑ᵢ E_i^out`, and
`fiber_energy_ratio` gives `∑ᵢ E_i^in = (r/(n-r)) · ∑ᵢ E_i^out`. Solving,
`∑ᵢ E_i^in = r · E(g)` and `∑ᵢ E_i^out = (n - r) · E(g)`, so both terms in the average equal
`E(g)`.

This form suits separate Poincaré bounds on the in-fibers and out-fibers: with `θ = r/n`, the
weights `θ/r` and `(1 - θ)/(n - r)` that such bounds produce both equal `1/n`.
-/
lemma _root_.Slice.UniqueTester.energy_decomposition_averaged
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ)
    (E_i_in : Fin n → ℝ)
    (E_i_out : Fin n → ℝ)
    (h_E_i_in : ∀ i, E_i_in i = (1/2) * avg (fun S : Slice n r =>
      if i ∈ S.val then
        (1 / ((r - 1 : ℝ) * (n - r : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.1 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0))
      else 0))
    (h_E_i_out : ∀ i, E_i_out i = (1/2) * avg (fun S : Slice n r =>
      if i ∉ S.val then
        (1 / ((r : ℝ) * (n - r - 1 : ℝ))) *
          ((transitions S).attach.sum (fun ab =>
            if ab.1.2 ≠ i then
              have hmem : ab.1 ∈ transitions S := ab.2
              (g S - g (step S ab.1.1 ab.1.2 hmem))^2
            else 0))
      else 0)) :
    energy g = (1/2) * ((1/r) * ∑ i : Fin n, E_i_in i + (1/(n-r)) * ∑ i : Fin n, E_i_out i) := by


  have hr_pos : (0 : ℝ) < r := by norm_cast; omega
  have hrn_lt : r < n := by omega
  have hrn_pos : (0 : ℝ) < n - r := by
    exact sub_pos.mpr (by exact_mod_cast hrn_lt)
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this


  have h_decomp := energy_decomposition_by_fibers hr hrn g E_i_in E_i_out h_E_i_in h_E_i_out




  -- `∑ᵢ E_i^in = (r/(n-r)) · ∑ᵢ E_i^out` (`fiber_energy_ratio`).
  have h_ratio_temp : ∑ i : Fin n, E_i_in i = ((r : ℝ) / (n - r : ℝ)) * ∑ i : Fin n, E_i_out i :=
    fiber_energy_ratio hr hrn g E_i_in E_i_out h_E_i_in h_E_i_out

  -- Solve `n · E(g) = X + Y`, `X = (r/(n-r)) · Y`.
  have h_sum_in : ∑ i : Fin n, E_i_in i = r * energy g := by
    have h_total : (n : ℝ) * energy g = ∑ i : Fin n, E_i_in i + ∑ i : Fin n, E_i_out i := by
      rw [← Finset.sum_add_distrib]
      rw [h_decomp]
      field_simp [hn_pos.ne']

    rw [h_ratio_temp] at h_total
    have h_factor : (r : ℝ) / (n - r : ℝ) + 1 = (n : ℝ) / (n - r : ℝ) := by
      field_simp [hrn_pos.ne']; ring
    have h_factor_apply : (r : ℝ) / (n - r : ℝ) * ∑ i : Fin n, E_i_out i + ∑ i : Fin n, E_i_out i =
        ((r : ℝ) / (n - r : ℝ) + 1) * ∑ i : Fin n, E_i_out i := by ring
    rw [h_factor_apply, h_factor] at h_total
    have h_sum_out_derived : ∑ i : Fin n, E_i_out i = (n - r : ℝ) * energy g := by
      field_simp [hn_pos.ne', hrn_pos.ne'] at h_total ⊢; linarith
    rw [h_ratio_temp, h_sum_out_derived]
    field_simp [hrn_pos.ne']

  have h_sum_out : ∑ i : Fin n, E_i_out i = (n - r) * energy g := by
    have h_total : (n : ℝ) * energy g = ∑ i : Fin n, E_i_in i + ∑ i : Fin n, E_i_out i := by
      rw [← Finset.sum_add_distrib]; rw [h_decomp]; field_simp [hn_pos.ne']
    rw [h_sum_in] at h_total; linarith

  have h_ratio : ∑ i : Fin n, E_i_in i = ((r : ℝ) / (n - r : ℝ)) * ∑ i : Fin n, E_i_out i := by
    rw [h_sum_in, h_sum_out]
    field_simp [hrn_pos.ne']


  calc energy g
      = (1/2) * (energy g + energy g) := by ring
    _ = (1/2) * ((1/r) * (r * energy g) + (1/(n-r)) * ((n-r) * energy g)) := by
        field_simp [hr_pos.ne', hrn_pos.ne']
    _ = (1/2) * ((1/r) * ∑ i : Fin n, E_i_in i + (1/(n-r)) * ∑ i : Fin n, E_i_out i) := by
        rw [← h_sum_in, ← h_sum_out]

/-! ### Symmetry and eigenvalues of the Johnson walk

The Johnson walk on `J(n, r)` has eigenvalues `λ_d = 1 - d(n-d+1)/(r(n-r))`; its spectral gap
is `1 - λ_1 = n/(r(n-r))`. This part of the file proves that the coordinate permutations act
isometrically and commute with the walk, defines the monomials `χ_I` and zonal functions `Z_d`,
shows `1 - λ_d ≥ 1 - λ_1` for `d ≥ 2`, and relates the conditional variances on the coordinate
fibers `{S : i ∈ S}` and `{S : i ∉ S}` to variances on the smaller slices `J(n-1, r-1)` and
`J(n-1, r)`.
-/

/-! ## Permutation action equivariance

The symmetric group `S_n` acts on functions `f : Slice n r → ℝ` by permuting coordinates. The
action preserves the L² inner product and commutes with the Markov operator. The action laws
(`permOnSlice_comp`, `permOnSlice_one`, `permOnSlice_inv`, `permOnSlice_inv'`), the `MulAction`
instance and `permAct` are in `Slice.PermAction`. -/

/--
The permutation action is an L² isometry: `⟨σ·f, σ·g⟩ = ⟨f, g⟩`.

Follows from change of variables: since `σ` is a bijection on slices, summing
`f(σ⁻¹S)·g(σ⁻¹S)` over all `S` equals summing `f(T)·g(T)` over all `T`.
-/
lemma _root_.Slice.UniqueTester.permAct_isometry {m k : ℕ} (σ : Equiv.Perm (Fin m)) (f g : Slice m k → ℝ) :
    l2Inner (permAct σ f) (permAct σ g) = l2Inner f g := by
  unfold permAct l2Inner avg
  congr 1
  -- Reindex along the bijection `S ↦ σ⁻¹ S`.
  classical
  let e : Equiv (Slice m k) (Slice m k) := {
    toFun := fun S => permOnSlice σ⁻¹ S
    invFun := fun S => permOnSlice σ S
    left_inv := fun S => permOnSlice_inv' σ S
    right_inv := fun S => permOnSlice_inv σ S
  }
  rw [Fintype.sum_equiv e (fun S => f (permOnSlice σ⁻¹ S) * g (permOnSlice σ⁻¹ S))
      (fun S => f S * g S) (fun S => by simp [e])]

/-- Transitions are equivariant: `(a,b)` is a transition from `S` iff `(σa, σb)` is a transition
from `σS`. -/
lemma _root_.Slice.UniqueTester.transitions_perm {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : Slice m k) (a b : Fin m) :
    (a, b) ∈ transitions S ↔ (σ a, σ b) ∈ transitions (permOnSlice σ S) := by
  classical
  simp only [mem_transitions, permOnSlice_mem]
  constructor
  · intro ⟨ha, hb⟩
    constructor
    · simpa using ha
    · simpa using hb
  · intro ⟨ha, hb⟩
    constructor
    · have : σ⁻¹ (σ a) = a := by simp
      rwa [← this]
    · have : σ⁻¹ (σ b) = b := by simp
      rwa [← this]

/-- The step operation commutes with permutation: `σ(step S a b) = step (σS) (σa) (σb)`. -/
lemma _root_.Slice.UniqueTester.step_perm {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : Slice m k) (a b : Fin m)
    (h : (a, b) ∈ transitions S) :
    permOnSlice σ (step S a b h) =
    step (permOnSlice σ S) (σ a) (σ b) ((transitions_perm σ S a b).mp h) := by
  classical
  ext i
  have ha := (mem_transitions.mp h).1
  have hb := (mem_transitions.mp h).2
  -- Unfold membership in both steps and compare the two disjunctions through `σ`.
  simp only [permOnSlice_mem, step, Slice.swap, Subtype.coe_mk, Finset.mem_insert, Finset.mem_erase, ne_eq]
  constructor
  · intro h
    obtain (h_eq | ⟨h_ne, h_in⟩) := h
    · left
      calc i = σ (σ⁻¹ i) := by simp
           _ = σ b := by rw [h_eq]
    · right
      constructor
      · intro h_eq
        apply h_ne
        calc σ⁻¹ i = σ⁻¹ (σ a) := by rw [h_eq]
                 _ = a := by simp
      · exact h_in
  · intro h
    obtain (h_eq | ⟨h_ne, h_in⟩) := h
    · left
      calc σ⁻¹ i = σ⁻¹ (σ b) := by rw [h_eq]
               _ = b := by simp
    · right
      constructor
      · intro h_eq
        apply h_ne
        calc i = σ (σ⁻¹ i) := by simp
             _ = σ a := by rw [h_eq]
      · exact h_in

/--
The Markov operator commutes with the permutation action: `P(σ·f) = σ·(Pf)`. The transitions
from `σ⁻¹ S` are the images under `σ⁻¹` of the transitions from `S` (`transitions_perm`,
`step_perm`).
-/
lemma _root_.Slice.markovOp_equivariant {m k : ℕ} (σ : Equiv.Perm (Fin m)) (f : Slice m k → ℝ) :
    markovOp (permAct σ f) = permAct σ (markovOp f) := by
  ext S
  unfold permAct
  simp only [markovOp_def]
  congr 1
  -- The bijection between the transitions from `S` and from `σ⁻¹ S`.
  classical
  let e : Equiv (transitions S) (transitions (permOnSlice σ⁻¹ S)) := {
    toFun := fun ⟨⟨a, b⟩, h⟩ =>
      ⟨⟨σ⁻¹ a, σ⁻¹ b⟩, (transitions_perm σ⁻¹ S a b).mp h⟩
    invFun := fun ⟨⟨a', b'⟩, h'⟩ =>
      ⟨⟨σ a', σ b'⟩, by
        have : permOnSlice σ (permOnSlice σ⁻¹ S) = S := permOnSlice_inv' σ S
        rw [← this]
        exact (transitions_perm σ (permOnSlice σ⁻¹ S) a' b').mp h'⟩
    left_inv := fun ⟨⟨a, b⟩, h⟩ => by simp
    right_inv := fun ⟨⟨a', b'⟩, h'⟩ => by simp
  }
  exact Fintype.sum_equiv e
    (fun ab => f (permOnSlice σ⁻¹ (step S ab.1.1 ab.1.2 ab.2)))
    (fun ab => f (step (permOnSlice σ⁻¹ S) ab.1.1 ab.1.2 ab.2))
    (fun ⟨⟨a, b⟩, h⟩ => by
      simp only [e, Equiv.coe_fn_mk]
      rw [step_perm σ⁻¹ S a b h])

/-- The base set `B = {0, 1, …, k-1} ⊆ Fin m`, the block of coordinates on which the zonal
functions `zonalFunction m k d` are built. -/
def _root_.Slice.baseSet (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => i.val < k)

/--
The monomial `χ_I(S) = ∏_{i ∈ I} ψ_i(S)` for `I ⊆ Fin m`, where
`ψ_i = centeredCoordIndicator i` is the centered coordinate indicator `1_{i ∈ S} - k/m`.
-/
noncomputable def _root_.Slice.monomial {m k : ℕ} (I : Finset (Fin m)) : Slice m k → ℝ :=
  fun S => ∏ i ∈ I, centeredCoordIndicator i S

/--
The zonal function of degree `d`: the sum `Z_d(S) = ∑_{I ⊆ B, |I| = d} χ_I(S)` of the degree-`d`
monomials on the base set `B = baseSet m k`. It is invariant under the permutations fixing `B`.
-/
noncomputable def _root_.Slice.zonalFunction (m k d : ℕ) : Slice m k → ℝ :=
  fun S => ∑ I ∈ (Finset.powerset (baseSet m k)).filter (fun I => I.card = d),
    monomial I S

/--
The zonal function of degree 0 is the constant function 1.

The only subset `I` with `|I| = 0` is the empty set, and `χ_∅ = 1` (empty product).
-/
lemma _root_.Slice.UniqueTester.zonalFunction_zero (m k : ℕ) :
    zonalFunction m k 0 = fun _ => 1 := by
  ext S
  unfold zonalFunction monomial
  -- The only subset with cardinality 0 is the empty set
  have h_singleton : (Finset.powerset (baseSet m k)).filter (fun I => I.card = 0) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro ⟨_, hcard⟩
      exact Finset.card_eq_zero.mp hcard
    · intro h
      rw [h]
      simp [baseSet]
  rw [h_singleton]
  simp only [Finset.sum_singleton]
  simp [Finset.prod_empty]

/--
The zonal function of degree 1 is a linear combination `∑_{i ∈ B} cᵢ ψ_i` of the centered
coordinate indicators on the base set (with all `cᵢ = 1`).
-/
lemma _root_.Slice.UniqueTester.zonalFunction_one_degree1 (m k : ℕ) :
    ∃ (coeffs : Fin m → ℝ), zonalFunction m k 1 =
      fun S => ∑ i ∈ baseSet m k, coeffs i * centeredCoordIndicator i S := by
  use fun _ => 1
  ext S
  unfold zonalFunction monomial
  simp only [one_mul]
  have key : ∑ I ∈ (Finset.powerset (baseSet m k)).filter (fun I => I.card = 1),
      ∏ i ∈ I, centeredCoordIndicator i S =
      ∑ i ∈ baseSet m k, centeredCoordIndicator i S := by
    -- The `1`-subsets of `B` are the singletons `{i}`, `i ∈ B`.
    have h_eq : (Finset.powerset (baseSet m k)).filter (fun I => I.card = 1) =
        (baseSet m k).image (fun i => {i}) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · intro ⟨hsub, hcard⟩
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
        use i
        constructor
        · have : i ∈ I := by rw [hi]; exact Finset.mem_singleton_self i
          exact hsub this
        · exact hi.symm
      · intro ⟨i, hi, hI⟩
        rw [← hI]
        exact ⟨Finset.singleton_subset_iff.mpr hi, Finset.card_singleton i⟩
    rw [h_eq]
    rw [Finset.sum_image]
    · congr 1
      ext i
      simp [Finset.prod_singleton]
    · intros i _ j _ hij
      exact Finset.singleton_inj.mp hij
  exact key

/--
Value of `coordIndicator i` after a step from `S` that removes `a` and inserts `b`.

The result depends on whether `i` equals `a`, `b`, or neither:
- If `i = a`: returns 0 (since `a` was removed)
- If `i = b`: returns 1 (since `b` was inserted)
- Otherwise: returns `coordIndicator i S` (unchanged)
-/
lemma _root_.Slice.UniqueTester.coordIndicator_after_step (m k : ℕ) (i a b : Fin m) (S : Slice m k)
    (hab : (a, b) ∈ transitions S) :
  coordIndicator i (step S a b hab) =
    if i = a then 0
    else if i = b then 1
    else coordIndicator i S := by
  unfold coordIndicator
  have hab_mem := mem_transitions.mp hab
  by_cases hia : i = a
  · -- Case `i = a`.
    have hne : ¬(a = b) := by
      intro h
      subst h
      exact hab_mem.2 hab_mem.1
    subst hia
    simp [mem_step_iff, hab_mem, hne]
  · by_cases hib : i = b
    · -- Case `i = b`.
      subst hib
      simp [mem_step_iff, hia]
    · -- Case `i ≠ a`, `i ≠ b`: membership is unchanged.
      simp only [hia, hib, ite_false]
      simp only [mem_step_iff]
      have h_equiv : ((i ∈ S.val ∧ i ≠ a) ∨ i = b) ↔ i ∈ S.val := by
        tauto
      simp [h_equiv]

/-- Value of `centeredCoordIndicator i` after a step that removes `a` and inserts `b`. -/
lemma _root_.Slice.centeredCoordIndicator_after_step (m k : ℕ) (i a b : Fin m) (S : Slice m k)
    (hab : (a, b) ∈ transitions S) :
  centeredCoordIndicator i (step S a b hab) =
    if i = a then -((k : ℝ) / (m : ℝ))
    else if i = b then 1 - (k : ℝ) / (m : ℝ)
    else centeredCoordIndicator i S := by
  unfold centeredCoordIndicator
  rw [coordIndicator_after_step]
  split_ifs <;> ring

/-- For `1 ≤ d ≤ m - 1`, `d(m - d + 1) ≥ m`. -/
lemma _root_.Slice.UniqueTester.d_mul_m_sub_d_add_one_ge_m {m d : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m - 1) :
    (d : ℝ) * ((m : ℝ) - d + 1) ≥ (m : ℝ) := by
  -- d(m - d + 1) - m = (d - 1)(m - d) ≥ 0
  have : (d : ℝ) * ((m : ℝ) - d + 1) - (m : ℝ)
        = ((d : ℝ) - 1) * ((m : ℝ) - d) := by ring
  have h1 : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have h2 : 0 ≤ (m : ℝ) - d := by
    have : (d : ℝ) ≤ (m - 1 : ℕ) := Nat.cast_le.mpr hdm
    have hm1 : (m - 1 : ℕ) ≤ m := Nat.pred_le m
    have : (d : ℝ) ≤ (m : ℝ) := by
      calc (d : ℝ) ≤ (m - 1 : ℕ) := Nat.cast_le.mpr hdm
        _ ≤ (m : ℝ) := Nat.cast_le.mpr hm1
    linarith
  have : 0 ≤ (d : ℝ) * ((m : ℝ) - d + 1) - (m : ℝ) := by
    calc 0 = ((d : ℝ) - 1) * 0 := by ring
      _ ≤ ((d : ℝ) - 1) * ((m : ℝ) - d) := mul_le_mul_of_nonneg_left (by linarith : 0 ≤ (m : ℝ) - d) h1
      _ = (d : ℝ) * ((m : ℝ) - d + 1) - (m : ℝ) := by ring
  linarith

/--
For `1 < k < m` and `2 ≤ d ≤ m - 1`, the eigenvalue gap `1 - λ_d` is at least the spectral gap
`1 - λ_1 = m/(k(m-k))`, because `1 - λ_d = d(m - d + 1)/(k(m-k))` and `d(m - d + 1) ≥ m`.
-/
lemma _root_.Slice.UniqueTester.spectral_gap_higher_degrees (m k d : ℕ) (hk : 1 < k) (hkm : k < m)
    (hd : 2 ≤ d) (hdm : d ≤ m - 1) :
    1 - lambdaDeg m k d ≥ spectralGap m k := by
  unfold lambdaDeg spectralGap
  -- `1 - λ_d = (m d - d (d - 1))/(k(m-k)) = d(m - d + 1)/(k(m-k)) ≥ m/(k(m-k))`.

  have h_denom_pos : 0 < (k : ℝ) * ((m : ℝ) - k) := by
    apply mul_pos
    · norm_num; omega
    · have h_sub_pos : 0 < m - k := by omega
      norm_num
      omega

  have h_simplify : 1 - (1 - ((m : ℝ) * d - d * (d - 1)) / (k * (m - k)))
                   = ((m : ℝ) * d - d * (d - 1)) / (k * (m - k)) := by ring

  rw [h_simplify]

  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ (k : ℝ) * ((m : ℝ) - k))

  have h_arith : (m : ℝ) * (d : ℝ) - (d : ℝ) * ((d : ℝ) - 1)
                = (d : ℝ) * ((m : ℝ) - (d : ℝ) + 1) := by ring
  rw [h_arith]
  exact d_mul_m_sub_d_add_one_ge_m (by omega : 1 ≤ d) hdm

/--
Variance correspondence for in-fibers: for `1 < r < n` and
`Var_in = E[1_{i ∈ S} (g - αᵢ)²] / (r/n)` the conditional variance of `g` given `i ∈ S`, there is
a function on `Slice (n-1) (r-1)` with variance `Var_in`.

The witness is `T ↦ g(T ∪ {i})`, transported along the bijection between `Slice (n-1) (r-1)`
and the fiber `{S : i ∈ S}`. The statement itself is existential and does not record the
witness.
-/
lemma _root_.Slice.UniqueTester.variance_in_fiber_correspondence
    (hr : 1 < r) (hrn : r < n)
    (g : Slice n r → ℝ) (i : Fin n)
    (Var_in : ℝ)
    (h_Var_in : Var_in =
      avg (fun S => if i ∈ S.val then (g S - conditionalMean g i)^2 else 0) / (r/n)) :
    ∃ (f_fiber : Slice (n-1) (r-1) → ℝ),
      variance f_fiber = Var_in := by
  -- With `f_fiber(T) = g(T ∪ {i})`, `Var[f_fiber] = (n/r) E[1_{i∈S} g²] - ((n/r) E[1_{i∈S} g])²`,
  -- which is `Var_in`.


  have hn_pos : 0 < n := by omega
  have hr_ge_one : 1 ≤ r := le_of_lt hr

  -- The embedding `φ : Slice (n-1) (r-1) → Slice n r`, `T ↦ {i} ∪ embed(T)`, where `embed`
  -- maps `Fin (n-1)` into `Fin n` skipping `i`; it is a bijection onto `{S : i ∈ S}`.
  have h_n_ge_1 : 1 ≤ n := by omega

  let embed : Fin (n-1) → Fin n := fun t =>
    if h : t.val < i.val then
      Fin.castLE (by omega : n - 1 ≤ n) t
    else
      ⟨t.val + 1, by omega⟩

  let φ : Slice (n-1) (r-1) → Slice n r := fun T =>
    let S_val : Finset (Fin n) := insert i (Finset.image embed T.val)
    have h_i_not_mem : i ∉ Finset.image embed T.val := by
      intro h_mem
      simp only [Finset.mem_image] at h_mem
      obtain ⟨t, ht, h_eq⟩ := h_mem
      by_cases h : t.val < i.val
      · unfold embed at h_eq
        rw [dite_eq_left h] at h_eq
        have h_val : t.val = i.val := by
          have := congrArg (·.val) h_eq
          simp only [Fin.val_castLE] at this
          exact this
        omega
      · unfold embed at h_eq
        rw [dite_eq_right h] at h_eq
        have h_val : t.val + 1 = i.val := by
          have := congrArg (·.val) h_eq
          simp only at this
          exact this
        omega
    have h_embed_inj : Function.Injective embed := by
      intro t₁ t₂ h_eq
      by_cases h₁ : t₁.val < i.val
      · by_cases h₂ : t₂.val < i.val
        · unfold embed at h_eq
          rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
          exact Fin.castLE_injective (by omega : n - 1 ≤ n) h_eq
        · unfold embed at h_eq
          rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
          have h_val : t₁.val = t₂.val + 1 := by
            have := congrArg (·.val) h_eq
            simp only [Fin.val_castLE] at this
            exact this
          omega
      · by_cases h₂ : t₂.val < i.val
        · unfold embed at h_eq
          rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
          have h_val : t₁.val + 1 = t₂.val := by
            have := congrArg (·.val) h_eq
            simp only [Fin.val_castLE] at this
            exact this
          omega
        · unfold embed at h_eq
          rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
          have h_val : t₁.val + 1 = t₂.val + 1 := by
            have := congrArg (·.val) h_eq
            simp only at this
            exact this
          omega
    have card_eq : S_val.card = r := by
      rw [Finset.card_insert_of_notMem h_i_not_mem]
      rw [Finset.card_image_of_injective _ h_embed_inj]
      have : (T : Finset (Fin (n-1))).card = r - 1 := T.property
      omega
    ⟨S_val, card_eq⟩

  let f_fiber : Slice (n-1) (r-1) → ℝ := fun T => g (φ T)

  use f_fiber

  unfold variance l2NormSq l2Inner mean

  -- `E[f_fiber] = αᵢ`: reindex along `φ`, and use `C(n-1, r-1) · n = C(n, r) · r`.
  have h_mean_fiber : avg f_fiber = conditionalMean g i := by
    have hr_pos : 0 < r := by omega
    have h_denom_ne := theta_ne_zero hr_pos hrn
    unfold avg f_fiber conditionalMean
    have h_φ_card : (Fintype.card (Slice (n-1) (r-1)) : ℝ) = Nat.choose (n - 1) (r - 1) := by
      show (Fintype.card (Slice (n-1) (r-1)) : ℝ) = Nat.choose (n - 1) (r - 1)
      norm_cast
      simp only [Slice.card]
    rw [h_φ_card]

    have h_sum_fiber : (∑ S : Slice n r, if i ∈ S.val then g S else 0) =
        ∑ T : Slice (n-1) (r-1), g (φ T) := by
      have h_filter : (∑ S : Slice n r, if i ∈ S.val then g S else 0) =
          ∑ S ∈ Finset.univ.filter (fun S => i ∈ S.val), g S := by
        have := Finset.sum_filter (s := Finset.univ) (p := fun S => i ∈ S.val) (f := g)
        exact this.symm
      rw [h_filter]
      symm
      apply Finset.sum_bij (fun T _ => φ T)
      · intro T _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [φ]
        exact Finset.mem_insert_self i _
      · -- injectivity
        intro T₁ _ T₂ _ h_eq
        apply Subtype.ext
        have h_val : (φ T₁).val = (φ T₂).val := congrArg Subtype.val h_eq
        simp only [φ] at h_val
        have h_not_mem₁ : i ∉ Finset.image embed T₁.val := by
          intro h_mem
          simp only [Finset.mem_image] at h_mem
          obtain ⟨t, _, h_eq_i⟩ := h_mem
          by_cases h : t.val < i.val
          · unfold embed at h_eq_i; rw [dite_eq_left h] at h_eq_i
            have : t.val = i.val := by simpa [Fin.val_castLE] using congrArg (·.val) h_eq_i
            omega
          · unfold embed at h_eq_i; rw [dite_eq_right h] at h_eq_i
            have : t.val + 1 = i.val := by simpa using congrArg (·.val) h_eq_i
            omega
        have h_not_mem₂ : i ∉ Finset.image embed T₂.val := by
          intro h_mem
          simp only [Finset.mem_image] at h_mem
          obtain ⟨t, _, h_eq_i⟩ := h_mem
          by_cases h : t.val < i.val
          · unfold embed at h_eq_i; rw [dite_eq_left h] at h_eq_i
            have : t.val = i.val := by simpa [Fin.val_castLE] using congrArg (·.val) h_eq_i
            omega
          · unfold embed at h_eq_i; rw [dite_eq_right h] at h_eq_i
            have : t.val + 1 = i.val := by simpa using congrArg (·.val) h_eq_i
            omega
        have h_image_eq : Finset.image embed T₁.val = Finset.image embed T₂.val := by
          have := finset_insert_inj h_not_mem₁ h_not_mem₂ h_val
          exact this
        -- `embed` is injective, so equal images give `T₁ = T₂`.
        ext t
        constructor
        · intro ht
          have : embed t ∈ Finset.image embed T₁.val := Finset.mem_image_of_mem embed ht
          rw [h_image_eq] at this
          simp only [Finset.mem_image] at this
          obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
              exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              omega
          rw [this]; exact ht'
        · intro ht
          have : embed t ∈ Finset.image embed T₂.val := Finset.mem_image_of_mem embed ht
          rw [← h_image_eq] at this
          simp only [Finset.mem_image] at this
          obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
              exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              omega
          rw [this]; exact ht'
      · -- Surjectivity: every S with i ∈ S comes from some T
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        -- Construct T by removing i and using unembed
        let unembed : (x : Fin n) → x ≠ i → Fin (n-1) := fun x _ =>
          if h : x.val < i.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
        let T_val := (S.val.erase i).attach.image (fun x => unembed x.val (Finset.ne_of_mem_erase x.property))
        have h_card : T_val.card = r - 1 := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_attach, Finset.card_erase_of_mem hS, S.property]
          · intro x y h_eq
            apply Subtype.ext
            apply Fin.ext
            by_cases hx : x.val.val < i.val <;> by_cases hy : y.val.val < i.val
            · simp only [unembed, dite_eq_left hx, dite_eq_left hy, Fin.mk_eq_mk] at h_eq; exact h_eq
            · simp only [unembed, dite_eq_left hx, dite_eq_right hy] at h_eq
              have : x.val.val = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hy_bound : y.val.val < n := y.val.is_lt
              have hy_ne : y.val ≠ i := Finset.ne_of_mem_erase y.property
              have hx_bound : x.val.val < n := x.val.is_lt
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_left hy] at h_eq
              have : x.val.val - 1 = y.val.val := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hx_ne : x.val ≠ i := Finset.ne_of_mem_erase x.property
              have hy_bound : y.val.val < n := y.val.is_lt
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_right hy] at h_eq
              have : x.val.val - 1 = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hx_ne : x.val ≠ i := Finset.ne_of_mem_erase x.property
              have hy_ne : y.val ≠ i := Finset.ne_of_mem_erase y.property
              omega
        use ⟨T_val, h_card⟩, Finset.mem_univ _
        apply Subtype.ext
        simp only [φ]
        ext x
        simp only [Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hx
          rcases hx with h_eq | ⟨t, ht, h_eq⟩
          · exact h_eq ▸ hS
          · simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ht
            obtain ⟨y_val, hy_mem, rfl⟩ := ht
            have hy_erase : y_val ∈ S.val := Finset.mem_of_mem_erase hy_mem
            have hy_ne : y_val ≠ i := Finset.ne_of_mem_erase hy_mem
            have h_embed_unembed : embed (unembed y_val hy_ne) = y_val := by
              unfold embed unembed
              by_cases h_lt : y_val.val < i.val
              · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
              · simp only [dite_eq_right h_lt]; apply Fin.ext
                have h_ne_val : y_val.val ≠ i.val := by intro h; apply hy_ne; apply Fin.ext; exact h
                have h_gt : y_val.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
                have h_ge_one : 1 ≤ y_val.val := Nat.one_le_of_lt h_gt
                have h_not_lt : ¬(y_val.val - 1 < i.val) := by omega
                simp only [dite_eq_right h_not_lt]
                exact Nat.sub_add_cancel h_ge_one
            have h_x_eq_y : x = y_val := h_eq.symm.trans h_embed_unembed
            rw [h_x_eq_y]; exact hy_erase
        · intro hx
          by_cases h_eq : x = i
          · left; exact h_eq
          · right
            have hx_erase : x ∈ S.val.erase i := Finset.mem_erase_of_ne_of_mem h_eq hx
            have hx_bound : x.val < n := x.is_lt
            use unembed x h_eq
            constructor
            · simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨x, hx_erase, rfl⟩
            · unfold embed unembed
              by_cases h_lt : x.val < i.val
              · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
              · simp only [dite_eq_right h_lt]; apply Fin.ext
                have h_ne_val : x.val ≠ i.val := by intro h; apply h_eq; apply Fin.ext; exact h
                have h_gt : x.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
                have h_ge_one : 1 ≤ x.val := Nat.one_le_of_lt h_gt
                have h_not_lt : ¬(x.val - 1 < i.val) := by omega
                simp only [dite_eq_right h_not_lt]
                exact Nat.sub_add_cancel h_ge_one
      · intro T _; rfl

    -- `C(n-1, r-1) · n = C(n, r) · r`
    have h_binom : ((n - 1).choose (r - 1) : ℝ) * n = (n.choose r : ℝ) * r := by
      have h_nat : (n - 1).choose (r - 1) * n = n.choose r * r := by
        rw [Nat.mul_comm]
        have hr_pos : 0 < r := by omega
        exact Probability.choose_mul_eq_of_pos hn_pos hr_pos
      norm_cast

    have h_Slice_card : (Fintype.card (Slice n r) : ℝ) = n.choose r := by
      simp

    simp only [avg, h_denom_ne, ite_false]
    rw [← h_sum_fiber]
    -- `C(n-1, r-1) = C(n, r) · (r/n)`.
    have h_eq : ((n - 1).choose (r - 1) : ℝ) = (n.choose r : ℝ) * ((r : ℝ) / (n : ℝ)) := by
      have h_binom_eq : ((n - 1).choose (r - 1) : ℝ) * (n : ℝ) = (n.choose r : ℝ) * (r : ℝ) := h_binom
      have h_r_lt_n : r < n := hrn
      have h_n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h_n_ne]
      exact h_binom_eq
    rw [h_eq, h_Slice_card]
    have h_r_lt_n : r < n := hrn
    have h_choose_pos : 0 < n.choose r := Nat.choose_pos (Nat.le_of_lt hrn)
    have h_choose_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_choose_pos.ne'
    field_simp [h_denom_ne, h_choose_ne]

  -- `E[f_fiber²] = E[1_{i ∈ S} g²] / (r/n)`, by the same bijection.
  have h_second_moment : avg (fun T => f_fiber T ^ 2) =
      avg (fun S : Slice n r => if i ∈ S.val then g S ^ 2 else 0) / (r/n) := by
    have hr_pos : 0 < r := by omega
    have h_denom_ne := theta_ne_zero hr_pos hrn
    unfold avg f_fiber
    have h_φ_card : (Fintype.card (Slice (n-1) (r-1)) : ℝ) = Nat.choose (n - 1) (r - 1) := by
      simp [Fintype.card_fin]
    simp only [h_φ_card]

    have h_sum_fiber : (∑ S : Slice n r, if i ∈ S.val then g S ^ 2 else 0) =
        ∑ T : Slice (n-1) (r-1), (g (φ T)) ^ 2 := by
      have h_filter : (∑ S : Slice n r, if i ∈ S.val then g S ^ 2 else 0) =
          ∑ S ∈ Finset.univ.filter (fun S => i ∈ S.val), g S ^ 2 := by
        have := Finset.sum_filter (s := Finset.univ) (p := fun S => i ∈ S.val) (f := fun S => g S ^ 2)
        exact this.symm
      rw [h_filter]
      symm
      apply Finset.sum_bij (fun T _ => φ T)
      · intro T _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
        exact Finset.mem_insert_self i _
      · intro T₁ _ T₂ _ h_eq
        apply Subtype.ext
        have h_val : (φ T₁).val = (φ T₂).val := congrArg Subtype.val h_eq
        simp only [φ] at h_val
        have h_not_mem₁ : i ∉ Finset.image embed T₁.val := by
          intro h_mem; simp only [Finset.mem_image] at h_mem
          obtain ⟨t, _, h_eq_i⟩ := h_mem
          by_cases h : t.val < i.val
          · unfold embed at h_eq_i; rw [dite_eq_left h] at h_eq_i
            have : t.val = i.val := by simpa [Fin.val_castLE] using congrArg (·.val) h_eq_i
            have : t.val < n - 1 := t.is_lt
            omega
          · unfold embed at h_eq_i; rw [dite_eq_right h] at h_eq_i
            have : t.val + 1 = i.val := by simpa using congrArg (·.val) h_eq_i
            have : t.val < n - 1 := t.is_lt
            omega
        have h_not_mem₂ : i ∉ Finset.image embed T₂.val := by
          intro h_mem; simp only [Finset.mem_image] at h_mem
          obtain ⟨t, _, h_eq_i⟩ := h_mem
          by_cases h : t.val < i.val
          · unfold embed at h_eq_i; rw [dite_eq_left h] at h_eq_i
            have : t.val = i.val := by simpa [Fin.val_castLE] using congrArg (·.val) h_eq_i
            have : t.val < n - 1 := t.is_lt
            omega
          · unfold embed at h_eq_i; rw [dite_eq_right h] at h_eq_i
            have : t.val + 1 = i.val := by simpa using congrArg (·.val) h_eq_i
            have : t.val < n - 1 := t.is_lt
            omega
        have h_image_eq : Finset.image embed T₁.val = Finset.image embed T₂.val := finset_insert_inj h_not_mem₁ h_not_mem₂ h_val
        ext t; constructor
        · intro ht; have : embed t ∈ Finset.image embed T₁.val := Finset.mem_image_of_mem embed ht
          rw [h_image_eq] at this; simp only [Finset.mem_image] at this; obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq; exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              apply Fin.ext; omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              apply Fin.ext; omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              apply Fin.ext; omega
          rw [this]; exact ht'
        · intro ht; have : embed t ∈ Finset.image embed T₂.val := Finset.mem_image_of_mem embed ht
          rw [← h_image_eq] at this; simp only [Finset.mem_image] at this; obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq; exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              apply Fin.ext; omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              apply Fin.ext; omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              apply Fin.ext; omega
          rw [this]; exact ht'
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        let unembed : (x : Fin n) → x ≠ i → Fin (n-1) := fun x _ =>
          if h : x.val < i.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
        let T_val := (S.val.erase i).attach.image (fun x => unembed x.val (Finset.ne_of_mem_erase x.property))
        have h_card : T_val.card = r - 1 := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_attach, Finset.card_erase_of_mem hS, S.property]
          · intro x y h_eq; apply Subtype.ext; apply Fin.ext
            by_cases hx : x.val.val < i.val <;> by_cases hy : y.val.val < i.val
            · simp only [unembed, dite_eq_left hx, dite_eq_left hy, Fin.mk_eq_mk] at h_eq; exact h_eq
            · simp only [unembed, dite_eq_left hx, dite_eq_right hy] at h_eq
              have : x.val.val = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hy_ne : y.val ≠ i := Finset.ne_of_mem_erase y.property
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_left hy] at h_eq
              have : x.val.val - 1 = y.val.val := Fin.mk_eq_mk.mp h_eq
              have hx_ne : x.val ≠ i := Finset.ne_of_mem_erase x.property
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_right hy] at h_eq
              have : x.val.val - 1 = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hx_ne : x.val ≠ i := Finset.ne_of_mem_erase x.property
              have hy_ne : y.val ≠ i := Finset.ne_of_mem_erase y.property
              omega
        use ⟨T_val, h_card⟩, Finset.mem_univ _; apply Subtype.ext; simp only [φ]; ext x
        simp only [Finset.mem_insert, Finset.mem_image]; constructor
        · intro hx; rcases hx with h_eq | ⟨t, ht, h_eq⟩
          · exact h_eq ▸ hS
          · simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ht
            obtain ⟨y_val, hy_mem, rfl⟩ := ht
            have hy_erase : y_val ∈ S.val := Finset.mem_of_mem_erase hy_mem
            have hy_ne : y_val ≠ i := Finset.ne_of_mem_erase hy_mem
            have h_embed_unembed : embed (unembed y_val hy_ne) = y_val := by
              unfold embed unembed
              by_cases h_lt : y_val.val < i.val
              · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
              · simp only [dite_eq_right h_lt]; apply Fin.ext
                have h_ne_val : y_val.val ≠ i.val := by intro h; apply hy_ne; apply Fin.ext; exact h
                have h_gt : y_val.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
                have h_ge_one : 1 ≤ y_val.val := Nat.one_le_of_lt h_gt
                have h_not_lt : ¬(y_val.val - 1 < i.val) := by omega
                simp only [dite_eq_right h_not_lt]
                exact Nat.sub_add_cancel h_ge_one
            have h_x_eq_y : x = y_val := h_eq.symm.trans h_embed_unembed
            rw [h_x_eq_y]; exact hy_erase
        · intro hx; by_cases h_eq : x = i
          · left; exact h_eq
          · right; have hx_erase : x ∈ S.val.erase i := Finset.mem_erase_of_ne_of_mem h_eq hx
            have hx_bound : x.val < n := x.is_lt
            use unembed x h_eq; constructor
            · simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨x, hx_erase, rfl⟩
            · unfold embed unembed; by_cases h_lt : x.val < i.val
              · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
              · simp only [dite_eq_right h_lt]; apply Fin.ext
                have h_ne_val : x.val ≠ i.val := by intro h; apply h_eq; apply Fin.ext; exact h
                have h_gt : x.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
                have h_ge_one : 1 ≤ x.val := Nat.one_le_of_lt h_gt
                have h_not_lt : ¬(x.val - 1 < i.val) := by omega
                simp only [dite_eq_right h_not_lt]
                exact Nat.sub_add_cancel h_ge_one
      · intro T _; rfl

    have h_binom : ((n - 1).choose (r - 1) : ℝ) * n = (n.choose r : ℝ) * r := by
      have h_nat : (n - 1).choose (r - 1) * n = n.choose r * r := by
        rw [Nat.mul_comm]
        have hr_pos : 0 < r := by omega
        exact Probability.choose_mul_eq_of_pos hn_pos hr_pos
      norm_cast

    have h_Slice_card : (Fintype.card (Slice n r) : ℝ) = n.choose r := by simp

    rw [h_sum_fiber, h_Slice_card]
    have h_eq : ((n - 1).choose (r - 1) : ℝ) = (n.choose r : ℝ) * ((r : ℝ) / (n : ℝ)) := by
      have h_binom_eq : ((n - 1).choose (r - 1) : ℝ) * (n : ℝ) = (n.choose r : ℝ) * (r : ℝ) := h_binom
      have h_r_lt_n : r < n := hrn
      have h_n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h_n_ne]
      exact h_binom_eq
    rw [h_eq]
    have h_r_lt_n : r < n := hrn
    have h_choose_pos : 0 < n.choose r := Nat.choose_pos (Nat.le_of_lt hrn)
    have h_choose_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_choose_pos.ne'
    field_simp [h_denom_ne, h_choose_ne]

  -- The variance identity `E[(X - μ)²] = E[X²] - μ²` on the fiber.
  calc avg (fun T => f_fiber T * f_fiber T) - avg f_fiber ^ 2
      = avg (fun T => f_fiber T ^ 2) - avg f_fiber ^ 2 := by
          have h_eq : (fun T => f_fiber T * f_fiber T) = (fun T => f_fiber T ^ 2) := by
            ext T
            ring
          rw [h_eq]
    _ = avg (fun S : Slice n r => if i ∈ S.val then g S ^ 2 else 0) / (r/n) -
        (conditionalMean g i) ^ 2 := by
          rw [h_mean_fiber, h_second_moment]
    _ = (avg (fun S : Slice n r => if i ∈ S.val then g S ^ 2 else 0) -
         (conditionalMean g i) ^ 2 * (r/n)) / (r/n) := by
          have h_theta_ne : (r : ℝ) / (n : ℝ) ≠ 0 := by
            apply div_ne_zero <;> exact Nat.cast_ne_zero.mpr (by omega)
          field_simp [h_theta_ne]
    _ = avg (fun S : Slice n r => if i ∈ S.val then (g S - conditionalMean g i) ^ 2 else 0) / (r/n) := by
          congr 1
          have h_expand : ∀ S, (if i ∈ S.val then (g S - conditionalMean g i) ^ 2 else (0 : ℝ)) =
              (if i ∈ S.val then g S ^ 2 - 2 * g S * conditionalMean g i + (conditionalMean g i) ^ 2 else 0) := by
            intro S
            by_cases h : i ∈ S.val <;> simp [h, pow_two, mul_comm]
            ring
          simp only [h_expand]
          unfold avg
          have : (∑ S : Slice n r, if i ∈ S.val then g S ^ 2 - 2 * g S * conditionalMean g i + (conditionalMean g i) ^ 2 else 0) =
                  (∑ S : Slice n r, if i ∈ S.val then g S ^ 2 else 0) -
                  2 * conditionalMean g i * (∑ S : Slice n r, if i ∈ S.val then g S else 0) +
                  (conditionalMean g i) ^ 2 * (∑ S : Slice n r, if i ∈ S.val then 1 else 0) := by
            have h1 : ∀ S : Slice n r, (if i ∈ S.val then g S ^ 2 - 2 * g S * conditionalMean g i + (conditionalMean g i) ^ 2 else 0) =
                      (if i ∈ S.val then g S ^ 2 else 0) - (if i ∈ S.val then 2 * g S * conditionalMean g i else 0) + (if i ∈ S.val then (conditionalMean g i) ^ 2 else 0) := by
              intro S
              by_cases h : i ∈ S.val <;> simp [h]
            simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            congr 2
            · rw [Finset.mul_sum]
              congr 1
              ext S
              by_cases h : i ∈ S.val <;> simp [h]
              ring
            · rw [Finset.mul_sum]
              congr 1
              ext S
              by_cases h : i ∈ S.val <;> simp [h]
          rw [this]
          have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
            apply Nat.cast_pos.mpr
            rw [Fintype.card_pos_iff]
            refine ⟨⟨Finset.image (Fin.castLE (Nat.le_of_lt hrn)) (Finset.univ : Finset (Fin r)), ?_⟩⟩
            rw [Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.le_of_lt hrn))]
            simp [Fintype.card_fin]
          have h_theta_ne : (r : ℝ) / (n : ℝ) ≠ 0 := by
            apply div_ne_zero <;> exact Nat.cast_ne_zero.mpr (by omega)
          -- `E[1_{i ∈ S}] = C(n-1, r-1)/C(n, r) = r/n`.
          have h_indicator_avg : ((∑ S : Slice n r, if i ∈ S.val then (1 : ℝ) else 0) : ℝ) /
                                 (Fintype.card (Slice n r) : ℝ) = r / n := by
            have h_sum_card : (∑ S : Slice n r, if i ∈ S.val then (1 : ℝ) else 0) =
                            Nat.choose (n - 1) (r - 1) := by
              simp only [Finset.sum_ite, Finset.sum_const]
              have : ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.val)).card =
                      Nat.choose (n - 1) (r - 1) := by
                classical
                rw [Slice.card_filter_mem i (Nat.zero_lt_of_lt hr)]
                rw [Finset.card_powersetCard]
                congr
                simp [Finset.card_sdiff, Finset.card_singleton]
              simp [this]
            rw [h_sum_card]
            rw [Slice.card]
            have hn_pos : 0 < n := by omega
            have h_card_nonzero : Nat.choose n r ≠ 0 := by
              exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega : r ≤ n))
            field_simp [h_card_nonzero]
            have h_nat : (n - 1).choose (r - 1) * n = n.choose r * r := by
              rw [Nat.mul_comm]
              have hr_pos : 0 < r := by omega
              exact Probability.choose_mul_eq_of_pos hn_pos hr_pos
            have h_real : ((n - 1).choose (r - 1) * n : ℝ) = (n.choose r * r : ℝ) := by
              norm_cast
            rw [h_real]
          have h_sum_indicator : (∑ S : Slice n r, if i ∈ S.val then (1 : ℝ) else 0) =
              (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) / (n : ℝ)) := by
            have := h_indicator_avg
            rw [div_eq_iff h_card_pos.ne'] at this
            rw [mul_comm] at this
            exact this
          have h_sum_g : (∑ S : Slice n r, if i ∈ S.val then g S else 0) =
              conditionalMean g i * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) / (n : ℝ)) := by
            have h_cm := conditionalMean_eq_of_denom_ne_zero g i h_theta_ne
            unfold avg at h_cm
            field_simp [h_theta_ne, h_card_pos.ne'] at h_cm ⊢
            linarith [h_cm]
          rw [h_sum_indicator, h_sum_g]
          field_simp [h_card_pos.ne']
          ring
    _ = Var_in := h_Var_in.symm

/--
Variance correspondence for out-fibers: for `0 < r < n` and
`Var_out = E[1_{i ∉ S} (g - βᵢ)²] / ((n-r)/n)` the conditional variance of `g` given `i ∉ S`
(with `βᵢ` the conditional mean given `i ∉ S`), there is a function on `Slice (n-1) r` with
variance `Var_out`.

The witness is `g` transported along the bijection between `Slice (n-1) r` and the fiber
`{S : i ∉ S}`. The statement itself is existential and does not record the witness.
-/
lemma _root_.Slice.UniqueTester.variance_out_fiber_correspondence
    (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ) (i : Fin n)
    (Var_out : ℝ)
    (h_Var_out : Var_out =
      let β_i := avg (fun S => if i ∉ S.val then g S else 0) / ((n-r)/n)
      avg (fun S => if i ∉ S.val then (g S - β_i)^2 else 0) / ((n-r)/n)) :
    ∃ (f_fiber : Slice (n-1) r → ℝ),
      variance f_fiber = Var_out := by
  -- With `f_fiber = g ∘ ψ`, `Var[f_fiber] = (n/(n-r)) E[1_{i∉S} g²] - βᵢ²`, which is `Var_out`.

  -- The embedding `ψ : Slice (n-1) r → Slice n r`, `T ↦ embed(T)`, where `embed` maps
  -- `Fin (n-1)` into `Fin n` skipping `i`; it is a bijection onto `{S : i ∉ S}`.

  let embed : Fin (n-1) → Fin n := fun t =>
    if h : t.val < i.val then
      Fin.castLE (by omega : n - 1 ≤ n) t
    else
      ⟨t.val + 1, by omega⟩

  let ψ : Slice (n-1) r → Slice n r := fun T =>
    let S_val : Finset (Fin n) := Finset.image embed T.val
    have h_i_not_mem : i ∉ S_val := by
      intro h_mem
      simp only [S_val, Finset.mem_image] at h_mem
      obtain ⟨t, ht, h_eq⟩ := h_mem
      by_cases h : t.val < i.val
      · unfold embed at h_eq
        rw [dite_eq_left h] at h_eq
        have h_val : t.val = i.val := by
          have := congrArg (·.val) h_eq
          simp only [Fin.val_castLE] at this
          exact this
        omega
      · unfold embed at h_eq
        rw [dite_eq_right h] at h_eq
        have h_val : t.val + 1 = i.val := by
          have := congrArg (·.val) h_eq
          simp at this
          exact this
        omega
    have h_embed_inj : Function.Injective embed := by
      intro t₁ t₂ h_eq
      by_cases h₁ : t₁.val < i.val
      · by_cases h₂ : t₂.val < i.val
        · unfold embed at h_eq
          rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
          exact Fin.castLE_injective (by omega : n - 1 ≤ n) h_eq
        · unfold embed at h_eq
          rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
          have h_val : t₁.val = t₂.val + 1 := congrArg (·.val) h_eq
          omega
      · by_cases h₂ : t₂.val < i.val
        · unfold embed at h_eq
          rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
          have h_val : t₁.val + 1 = t₂.val := congrArg (·.val) h_eq
          omega
        · unfold embed at h_eq
          rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
          have h_val : t₁.val + 1 = t₂.val + 1 := congrArg (·.val) h_eq
          omega
    have card_eq : S_val.card = r := by
      rw [Finset.card_image_of_injective _ h_embed_inj]
      exact T.property
    ⟨S_val, card_eq⟩

  let f_fiber : Slice (n-1) r → ℝ := fun T => g (ψ T)

  use f_fiber

  -- `E[f_fiber] = βᵢ`: reindex along `ψ`, and use `C(n-1, r) · n = C(n, r) · (n - r)`.
  let β_i := avg (fun S => if i ∉ S.val then g S else 0) / ((n-r)/n)

  have h_mean_fiber : mean f_fiber = β_i := by
    have hr_pos : 0 < r := by omega
    have h_denom_ne := one_minus_theta_ne_zero hr_pos hrn

    unfold mean avg f_fiber
    have h_φ_card : (Fintype.card (Slice (n-1) r) : ℝ) = Nat.choose (n - 1) r := by
      simp [Fintype.card_fin]
    simp only [h_φ_card]


    have h_sum_fiber : (∑ S : Slice n r, if i ∉ S.val then g S else 0) =
        ∑ T : Slice (n-1) r, g (ψ T) := by
      have h_filter : (∑ S : Slice n r, if i ∉ S.val then g S else 0) =
          ∑ S ∈ Finset.univ.filter (fun S => i ∉ S.val), g S := by
        have := Finset.sum_filter (s := Finset.univ) (p := fun S => i ∉ S.val) (f := g)
        exact this.symm
      rw [h_filter]
      symm
      apply Finset.sum_bij (fun T _ => ψ T)
      · -- ψ T is in the fiber (i ∉ (ψ T).val)
        intro T _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [ψ]
        intro h_mem
        simp only [Finset.mem_image] at h_mem
        obtain ⟨t, ht, h_eq⟩ := h_mem
        by_cases h : t.val < i.val
        · unfold embed at h_eq
          rw [dite_eq_left h] at h_eq
          have : t.val = i.val := by simpa [Fin.val_castLE] using congrArg (·.val) h_eq
          omega
        · unfold embed at h_eq
          rw [dite_eq_right h] at h_eq
          have : t.val + 1 = i.val := by simpa using congrArg (·.val) h_eq
          omega
      · -- Injectivity
        intro T₁ _ T₂ _ h_eq
        apply Subtype.ext
        have h_val : (ψ T₁).val = (ψ T₂).val := congrArg Subtype.val h_eq
        simp only [ψ] at h_val
        ext t; constructor
        · intro ht
          have : embed t ∈ Finset.image embed T₁.val := Finset.mem_image_of_mem embed ht
          rw [h_val] at this
          simp only [Finset.mem_image] at this
          obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
              exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              omega
          rw [this]; exact ht'
        · intro ht
          have : embed t ∈ Finset.image embed T₂.val := Finset.mem_image_of_mem embed ht
          rw [← h_val] at this
          simp only [Finset.mem_image] at this
          obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
              exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              omega
          rw [this]; exact ht'
      · -- Surjectivity: every S with i ∉ S comes from some T
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        let unembed : (x : Fin n) → x ≠ i → Fin (n-1) := fun x _ =>
          if h : x.val < i.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
        let T_val := S.val.attach.image (fun x => unembed x.val (by
          intro h_eq
          have : x.val ∈ S.val := x.property
          rw [h_eq] at this
          exact hS this))
        have h_card : T_val.card = r := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_attach, S.property]
          · intro x y h_eq
            apply Subtype.ext; apply Fin.ext
            by_cases hx : x.val.val < i.val <;> by_cases hy : y.val.val < i.val
            · simp only [unembed, dite_eq_left hx, dite_eq_left hy, Fin.mk_eq_mk] at h_eq; exact h_eq
            · simp only [unembed, dite_eq_left hx, dite_eq_right hy] at h_eq
              have : x.val.val = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hy_ne : y.val.val ≠ i.val := by
                intro h_eq_i
                have hy_mem : y.val ∈ S.val := y.property
                have : y.val = i := Fin.ext h_eq_i
                rw [this] at hy_mem
                exact hS hy_mem
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_left hy] at h_eq
              have : x.val.val - 1 = y.val.val := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hx_ne : x.val.val ≠ i.val := by
                intro h_eq_i
                have hx_mem : x.val ∈ S.val := x.property
                have : x.val = i := Fin.ext h_eq_i
                rw [this] at hx_mem
                exact hS hx_mem
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_right hy] at h_eq
              have : x.val.val - 1 = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hx_ne : x.val.val ≠ i.val := by
                intro h_eq_i
                have hx_mem : x.val ∈ S.val := x.property
                have : x.val = i := Fin.ext h_eq_i
                rw [this] at hx_mem
                exact hS hx_mem
              have hy_ne : y.val.val ≠ i.val := by
                intro h_eq_i
                have hy_mem : y.val ∈ S.val := y.property
                have : y.val = i := Fin.ext h_eq_i
                rw [this] at hy_mem
                exact hS hy_mem
              omega
        use ⟨T_val, h_card⟩, Finset.mem_univ _
        apply Subtype.ext; simp only [ψ]; ext x
        simp only [Finset.mem_image]; constructor
        · intro ⟨t, ht, h_eq⟩
          simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ht
          obtain ⟨y_val, hy_mem, rfl⟩ := ht
          have hy_ne : y_val ≠ i := by intro h; rw [h] at hy_mem; exact hS hy_mem
          have h_embed_unembed : embed (unembed y_val hy_ne) = y_val := by
            unfold embed unembed
            by_cases h_lt : y_val.val < i.val
            · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
            · simp only [dite_eq_right h_lt]; apply Fin.ext
              have h_ne_val : y_val.val ≠ i.val := by intro h; apply hy_ne; apply Fin.ext; exact h
              have h_gt : y_val.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
              have h_not_lt : ¬(y_val.val - 1 < i.val) := by omega
              simp only [dite_eq_right h_not_lt]
              omega
          have h_x_eq_y : x = y_val := h_eq.symm.trans h_embed_unembed
          rw [h_x_eq_y]; exact hy_mem
        · intro hx
          have hx_ne : x ≠ i := by intro h; rw [h] at hx; exact hS hx
          use unembed x hx_ne; constructor
          · simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨x, hx, rfl⟩
          · unfold embed unembed
            by_cases h_lt : x.val < i.val
            · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
            · simp only [dite_eq_right h_lt]; apply Fin.ext
              have h_ne_val : x.val ≠ i.val := by intro h; apply hx_ne; apply Fin.ext; exact h
              have h_gt : x.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
              have h_not_lt : ¬(x.val - 1 < i.val) := by omega
              simp only [dite_eq_right h_not_lt]
              omega
      · intro T _; rfl

    -- `C(n-1, r) · n = C(n, r) · (n-r)`
    have h_binom : ((n - 1).choose r : ℝ) * n = (n.choose r : ℝ) * (n - r) := by
      have h_nat : (n - 1).choose r * n = n.choose r * (n - r) := by
        -- `Nat.choose_mul_succ_eq` with `n - 1` and `r`.
        have h := Nat.choose_mul_succ_eq (n - 1) r
        have h_succ : (n - 1) + 1 = n := by omega
        rw [h_succ] at h
        exact h
      have h_r_le_n : r ≤ n := Nat.le_of_lt hrn
      rw [← Nat.cast_mul, h_nat, Nat.cast_mul, Nat.cast_sub h_r_le_n]

    have h_Slice_card : (Fintype.card (Slice n r) : ℝ) = n.choose r := by simp

    simp only [β_i]
    unfold avg
    rw [← h_sum_fiber, h_Slice_card]

    -- `C(n-1, r) = C(n, r) · ((n-r)/n)`.
    have h_eq : ((n - 1).choose r : ℝ) = (n.choose r : ℝ) * ((n - r : ℝ) / (n : ℝ)) := by
      have h_binom_eq : ((n - 1).choose r : ℝ) * (n : ℝ) = (n.choose r : ℝ) * (n - r : ℝ) := h_binom
      have h_n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h_n_ne]
      exact h_binom_eq
    rw [h_eq]

    have h_choose_pos : 0 < n.choose r := Nat.choose_pos (by omega : r ≤ n)
    have h_choose_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_choose_pos.ne'
    field_simp [h_denom_ne, h_choose_ne]


  have h_l2norm : l2NormSq f_fiber = avg (fun T => f_fiber T ^ 2) := by
    unfold l2NormSq l2Inner
    have h_eq : (fun S => f_fiber S * f_fiber S) = (fun T => f_fiber T ^ 2) := by
      ext T
      ring
    rw [h_eq]

  have h_variance_expand : variance f_fiber = avg (fun T => f_fiber T ^ 2) - β_i^2 := by
    rw [variance, h_mean_fiber, h_l2norm]

  -- `E[f_fiber²] = E[1_{i ∉ S} g²] / ((n-r)/n)`, by the same bijection.
  have h_second_moment : avg (fun T => f_fiber T ^ 2) =
      avg (fun S => if i ∉ S.val then (g S)^2 else 0) / ((n-r)/n) := by
    have hr_pos : 0 < r := by omega
    have h_denom_ne := one_minus_theta_ne_zero hr_pos hrn
    unfold avg f_fiber
    have h_φ_card : (Fintype.card (Slice (n-1) r) : ℝ) = Nat.choose (n - 1) r := by
      simp only [Slice.card]
    rw [h_φ_card]

    have h_sum_fiber : (∑ S : Slice n r, if i ∉ S.val then g S ^ 2 else 0) =
        ∑ T : Slice (n-1) r, (g (ψ T)) ^ 2 := by
      have h_filter : (∑ S : Slice n r, if i ∉ S.val then g S ^ 2 else 0) =
          ∑ S ∈ Finset.univ.filter (fun S => i ∉ S.val), g S ^ 2 := by
        have := Finset.sum_filter (s := Finset.univ) (p := fun S => i ∉ S.val) (f := fun S => g S ^ 2)
        exact this.symm
      rw [h_filter]
      symm
      apply Finset.sum_bij (fun T _ => ψ T)
      · intro T _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ψ]
        intro h_mem; simp only [Finset.mem_image] at h_mem
        obtain ⟨t, ht, h_eq⟩ := h_mem
        by_cases h : t.val < i.val
        · unfold embed at h_eq; rw [dite_eq_left h] at h_eq
          have : t.val = i.val := by simpa [Fin.val_castLE] using congrArg (·.val) h_eq
          omega
        · unfold embed at h_eq; rw [dite_eq_right h] at h_eq
          have : t.val + 1 = i.val := by simpa using congrArg (·.val) h_eq
          omega
      · intro T₁ _ T₂ _ h_eq
        apply Subtype.ext
        have h_val : (ψ T₁).val = (ψ T₂).val := congrArg Subtype.val h_eq
        simp only [ψ] at h_val
        ext t; constructor
        · intro ht
          have : embed t ∈ Finset.image embed T₁.val := Finset.mem_image_of_mem embed ht
          rw [h_val] at this; simp only [Finset.mem_image] at this
          obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
              exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              omega
          rw [this]; exact ht'
        · intro ht
          have : embed t ∈ Finset.image embed T₂.val := Finset.mem_image_of_mem embed ht
          rw [← h_val] at this; simp only [Finset.mem_image] at this
          obtain ⟨t', ht', h_eq⟩ := this
          have : t = t' := by
            by_cases h₁ : t.val < i.val <;> by_cases h₂ : t'.val < i.val
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_left h₂] at h_eq
              exact Fin.castLE_injective (by omega) h_eq.symm
            · unfold embed at h_eq; rw [dite_eq_left h₁, dite_eq_right h₂] at h_eq
              have : t.val = t'.val + 1 := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_left h₂] at h_eq
              have : t.val + 1 = t'.val := by simpa [Fin.val_castLE] using (congrArg (·.val) h_eq).symm
              omega
            · unfold embed at h_eq; rw [dite_eq_right h₁, dite_eq_right h₂] at h_eq
              have : t.val + 1 = t'.val + 1 := by simpa using (congrArg (·.val) h_eq).symm
              omega
          rw [this]; exact ht'
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        let unembed : (x : Fin n) → x ≠ i → Fin (n-1) := fun x _ =>
          if h : x.val < i.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
        let T_val := S.val.attach.image (fun x => unembed x.val (by
          intro h_eq; have : x.val ∈ S.val := x.property
          rw [h_eq] at this; exact hS this))
        have h_card : T_val.card = r := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_attach, S.property]
          · intro x y h_eq; apply Subtype.ext; apply Fin.ext
            by_cases hx : x.val.val < i.val <;> by_cases hy : y.val.val < i.val
            · simp only [unembed, dite_eq_left hx, dite_eq_left hy, Fin.mk_eq_mk] at h_eq; exact h_eq
            · simp only [unembed, dite_eq_left hx, dite_eq_right hy] at h_eq
              have : x.val.val = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hy_ne : y.val.val ≠ i.val := by
                intro h_eq_i
                have hy_mem : y.val ∈ S.val := y.property
                have : y.val = i := Fin.ext h_eq_i
                rw [this] at hy_mem
                exact hS hy_mem
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_left hy] at h_eq
              have : x.val.val - 1 = y.val.val := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hx_ne : x.val.val ≠ i.val := by
                intro h_eq_i
                have hx_mem : x.val ∈ S.val := x.property
                have : x.val = i := Fin.ext h_eq_i
                rw [this] at hx_mem
                exact hS hx_mem
              omega
            · simp only [unembed, dite_eq_right hx, dite_eq_right hy] at h_eq
              have : x.val.val - 1 = y.val.val - 1 := Fin.mk_eq_mk.mp h_eq
              have hx_bound : x.val.val < n := x.val.is_lt
              have hy_bound : y.val.val < n := y.val.is_lt
              have hx_ne : x.val.val ≠ i.val := by
                intro h_eq_i
                have hx_mem : x.val ∈ S.val := x.property
                have : x.val = i := Fin.ext h_eq_i
                rw [this] at hx_mem
                exact hS hx_mem
              have hy_ne : y.val.val ≠ i.val := by
                intro h_eq_i
                have hy_mem : y.val ∈ S.val := y.property
                have : y.val = i := Fin.ext h_eq_i
                rw [this] at hy_mem
                exact hS hy_mem
              omega
        use ⟨T_val, h_card⟩, Finset.mem_univ _
        apply Subtype.ext; simp only [ψ]; ext x
        simp only [Finset.mem_image]; constructor
        · intro ⟨t, ht, h_eq⟩
          simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ht
          obtain ⟨y_val, hy_mem, rfl⟩ := ht
          have hy_ne : y_val ≠ i := by intro h; rw [h] at hy_mem; exact hS hy_mem
          have h_embed_unembed : embed (unembed y_val hy_ne) = y_val := by
            unfold embed unembed
            by_cases h_lt : y_val.val < i.val
            · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
            · simp only [dite_eq_right h_lt]; apply Fin.ext
              have h_ne_val : y_val.val ≠ i.val := by intro h; apply hy_ne; apply Fin.ext; exact h
              have h_gt : y_val.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
              have h_not_lt : ¬(y_val.val - 1 < i.val) := by omega
              simp only [dite_eq_right h_not_lt]; omega
          have h_x_eq_y : x = y_val := h_eq.symm.trans h_embed_unembed
          rw [h_x_eq_y]; exact hy_mem
        · intro hx
          have hx_ne : x ≠ i := by intro h; rw [h] at hx; exact hS hx
          use unembed x hx_ne; constructor
          · simp only [T_val, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨x, hx, rfl⟩
          · unfold embed unembed
            by_cases h_lt : x.val < i.val
            · simp only [dite_eq_left h_lt]; apply Fin.ext; simp
            · simp only [dite_eq_right h_lt]; apply Fin.ext
              have h_ne_val : x.val ≠ i.val := by intro h; apply hx_ne; apply Fin.ext; exact h
              have h_gt : x.val > i.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp h_lt) (Ne.symm h_ne_val)
              have h_not_lt : ¬(x.val - 1 < i.val) := by omega
              simp only [dite_eq_right h_not_lt]; omega
      · intro T _; rfl

    have h_binom : ((n - 1).choose r : ℝ) * n = (n.choose r : ℝ) * (n - r) := by
      have h_nat : (n - 1).choose r * n = n.choose r * (n - r) := by
        -- `Nat.choose_mul_succ_eq` with `n - 1` and `r`.
        have h := Nat.choose_mul_succ_eq (n - 1) r
        have h_succ : (n - 1) + 1 = n := by omega
        rw [h_succ] at h
        exact h
      have h_r_le_n : r ≤ n := Nat.le_of_lt hrn
      rw [← Nat.cast_mul, h_nat, Nat.cast_mul, Nat.cast_sub h_r_le_n]

    have h_Slice_card : (Fintype.card (Slice n r) : ℝ) = n.choose r := by simp

    rw [h_sum_fiber, h_Slice_card]
    have h_eq : ((n - 1).choose r : ℝ) = (n.choose r : ℝ) * ((n - r : ℝ) / (n : ℝ)) := by
      have h_binom_eq : ((n - 1).choose r : ℝ) * (n : ℝ) = (n.choose r : ℝ) * (n - r : ℝ) := h_binom
      have h_n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h_n_ne]; exact h_binom_eq
    rw [h_eq]

    have h_choose_pos : 0 < n.choose r := Nat.choose_pos (by omega : r ≤ n)
    have h_choose_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_choose_pos.ne'
    field_simp [h_denom_ne, h_choose_ne]

  rw [h_Var_out]

  -- The variance identity `E[(X - βᵢ)²] = E[X²] - βᵢ²` on the fiber.
  have h_var_formula :
      avg (fun S => if i ∉ S.val then (g S - β_i)^2 else 0) / ((n-r)/n) =
      avg (fun S => if i ∉ S.val then (g S)^2 else 0) / ((n-r)/n) - β_i^2 := by
    have hr_pos : 0 < r := by omega
    have h_denom_ne := one_minus_theta_ne_zero hr_pos hrn
    have h_expand : ∀ S, (if i ∉ S.val then (g S - β_i) ^ 2 else (0 : ℝ)) =
        (if i ∉ S.val then g S ^ 2 - 2 * g S * β_i + β_i ^ 2 else 0) := by
      intro S
      by_cases h : i ∉ S.val <;> simp [h, pow_two, mul_comm, mul_assoc]
      ring
    simp only [h_expand]
    unfold avg
    have : (∑ S : Slice n r, if i ∉ S.val then g S ^ 2 - 2 * g S * β_i + β_i ^ 2 else 0) =
            (∑ S : Slice n r, if i ∉ S.val then g S ^ 2 else 0) -
            2 * β_i * (∑ S : Slice n r, if i ∉ S.val then g S else 0) +
            β_i ^ 2 * (∑ S : Slice n r, if i ∉ S.val then 1 else 0) := by
      have h1 : ∀ S : Slice n r, (if i ∉ S.val then g S ^ 2 - 2 * g S * β_i + β_i ^ 2 else 0) =
                (if i ∉ S.val then g S ^ 2 else 0) - (if i ∉ S.val then 2 * g S * β_i else 0) + (if i ∉ S.val then β_i ^ 2 else 0) := by
        intro S
        by_cases h : i ∉ S.val <;> simp [h]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 2
      · rw [Finset.mul_sum]
        congr 1; ext S
        by_cases h : i ∉ S.val <;> simp [h]; ring
      · rw [Finset.mul_sum]
        congr 1; ext S
        by_cases h : i ∉ S.val <;> simp [h]
    rw [this]
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      apply Nat.cast_pos.mpr
      rw [Fintype.card_pos_iff]
      refine ⟨⟨Finset.image (Fin.castLE (Nat.le_of_lt hrn)) (Finset.univ : Finset (Fin r)), ?_⟩⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.le_of_lt hrn))]
      simp [Fintype.card_fin]
    -- `E[1_{i ∉ S}] = C(n-1, r)/C(n, r) = (n-r)/n`.
    have h_indicator_avg : ((∑ S : Slice n r, if i ∉ S.val then (1 : ℝ) else 0) : ℝ) /
                           (Fintype.card (Slice n r) : ℝ) = (n - r) / n := by
      have h_sum_card : (∑ S : Slice n r, if i ∉ S.val then (1 : ℝ) else 0) =
                      Nat.choose (n - 1) r := by
        simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        have : ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∉ S.val)).card = (n - 1).choose r := by
          exact Slice.card_filter_notMem i
        rw [this]
        simp
      rw [h_sum_card, Slice.card]
      have h_choose_pos : 0 < n.choose r := Nat.choose_pos (by omega : r ≤ n)
      have h_choose_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_choose_pos.ne'
      have h_n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
      have h_binom_eq : ((n - 1).choose r : ℝ) * (n : ℝ) = (n.choose r : ℝ) * ((n : ℝ) - (r : ℝ)) := by
        have h := Nat.choose_mul_succ_eq (n - 1) r
        have h_succ : (n - 1) + 1 = n := by omega
        rw [h_succ] at h
        have h_r_le_n : r ≤ n := Nat.le_of_lt hrn
        rw [← Nat.cast_mul, h, Nat.cast_mul, Nat.cast_sub h_r_le_n]
      field_simp [h_choose_ne, h_n_ne]
      linarith [h_binom_eq]
    have h_sum_indicator : (∑ S : Slice n r, if i ∉ S.val then (1 : ℝ) else 0) =
        (Fintype.card (Slice n r) : ℝ) * ((n - r : ℝ) / (n : ℝ)) := by
      have := h_indicator_avg
      rw [div_eq_iff h_card_pos.ne'] at this
      rw [mul_comm] at this
      exact this
    have h_sum_g : (∑ S : Slice n r, if i ∉ S.val then g S else 0) =
        β_i * (Fintype.card (Slice n r) : ℝ) * ((n - r : ℝ) / (n : ℝ)) := by
      have hr_pos : 0 < r := by omega
      have h_denom_ne := one_minus_theta_ne_zero hr_pos hrn
      unfold β_i avg
      field_simp [h_denom_ne, h_card_pos.ne']
      have h_n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
      have h_nr_ne : (n : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (by norm_cast; omega)
      have h_prod_ne : (n : ℝ) * ((n : ℝ) - (r : ℝ)) ≠ 0 := mul_ne_zero h_n_ne h_nr_ne
      rw [mul_assoc, mul_div_assoc, div_self h_prod_ne, mul_one]
    rw [h_sum_indicator, h_sum_g]
    have h_n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
    have h_nr_ne : (n : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (by norm_cast; omega)
    field_simp [h_denom_ne, h_card_pos.ne', h_n_ne, h_nr_ne]
    ring

  calc variance f_fiber
      = avg (fun T => f_fiber T ^ 2) - β_i^2           := h_variance_expand
    _ = avg (fun S => if i ∉ S.val then (g S)^2 else 0) / ((n-r)/n) - β_i^2
                                                        := by rw [h_second_moment]
    _ = avg (fun S => if i ∉ S.val then (g S - β_i)^2 else 0) / ((n-r)/n)
                                                        := h_var_formula.symm

/-! ### Conditional mean bounds for `[0, 1]`-valued functions -/

/-- For `x ∈ [0, 1]`, `x(1 - x) ≤ 1 - x`. -/
lemma _root_.Slice.UniqueTester.mul_one_sub_self_le_one_sub {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1) :
    x * (1 - x) ≤ 1 - x := by
  -- `1 - x - x(1 - x) = (1 - x)² ≥ 0`.
  nlinarith [sq_nonneg x, sq_nonneg (1 - x), _h0, _h1]

/-- The conditional mean of a nonnegative function is nonnegative. -/
lemma _root_.Slice.UniqueTester.conditionalMean_nonneg (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ) (h_nonneg : ∀ S, 0 ≤ g S) (i : Fin n) :
    0 ≤ conditionalMean g i := by
  have h_denom_ne := theta_ne_zero hr hrn
  rw [conditionalMean_eq_of_denom_ne_zero g i h_denom_ne]
  apply div_nonneg
  · have h_nonempty : Nonempty (Slice n r) := by
      have h_pos := card_slice_pos (le_of_lt hrn)
      exact Fintype.card_pos_iff.mp h_pos
    apply avg_nonneg (α := Slice n r)
    intro S
    by_cases h : i ∈ S.val <;> simp [h]
    exact h_nonneg S
  · have h1 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have h2 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)
    exact le_of_lt (div_pos h1 h2)

/-- The conditional mean of a function bounded above by 1 is at most 1. -/
lemma _root_.Slice.UniqueTester.conditionalMean_le_one (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ) (h_bounded : ∀ S, g S ≤ 1) (i : Fin n) :
    conditionalMean g i ≤ 1 := by
  have h_denom_ne := theta_ne_zero hr hrn
  rw [conditionalMean_eq_of_denom_ne_zero g i h_denom_ne]
  have h_nonempty : Nonempty (Slice n r) := by
    have h_pos := card_slice_pos (le_of_lt hrn)
    exact Fintype.card_pos_iff.mp h_pos
  have h_avg_le : avg (fun S : Slice n r => if i ∈ S.val then g S else 0) ≤
                  avg (fun S : Slice n r => if i ∈ S.val then 1 else 0) := by
    apply avg_le_of_pointwise (α := Slice n r)
    intro S
    by_cases h : i ∈ S.val <;> simp [h]
    exact h_bounded S
  have h_prob := prob_coord_present hr (le_of_lt hrn) i
  calc avg (fun S : Slice n r => if i ∈ S.val then g S else 0) / (r / n)
      ≤ avg (fun S : Slice n r => if i ∈ S.val then 1 else 0) / (r / n) := by
        apply div_le_div_of_nonneg_right h_avg_le
        have h1 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have h2 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)
        exact le_of_lt (div_pos h1 h2)
    _ = (r / n) / (r / n) := by rw [h_prob]
    _ = 1 := by apply div_self; exact h_denom_ne

/-- The conditional mean of a `[0,1]`-bounded function lies in `[0,1]`. -/
lemma _root_.Slice.UniqueTester.conditionalMean_bounds (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ) (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1) (i : Fin n) :
    0 ≤ conditionalMean g i ∧ conditionalMean g i ≤ 1 := by
  constructor
  · exact conditionalMean_nonneg hr hrn g (fun S => (h_bounded S).1) i
  · exact conditionalMean_le_one hr hrn g (fun S => (h_bounded S).2) i

/-! ### Energy bounds from the deficit

Bounds on the energy in terms of the deficit `∑ᵢ (1 - αᵢ)`, from
`energy_profile_upper_deficit`. -/

/-- The constant `n (n - 1) / (n - r)²` in the energy bound `energy_via_profile`. For
`r ≤ θ n` with `θ < 1` it is less than `n² / (n - r)² ≤ 1/(1 - θ)²`. -/
def _root_.Slice.UniqueTester.energy_profile_const (n r : ℕ) : ℝ :=
  (n - 1 : ℝ) * n / (n - r : ℝ) ^ 2

/-- The energy profile constant is positive when `1 < r < n`. -/
lemma _root_.Slice.UniqueTester.energy_profile_const_pos (hr : 1 < r) (hrn : r < n) :
    0 < energy_profile_const n r := by
  unfold energy_profile_const
  apply div_pos
  · apply mul_pos
    · have h : 2 ≤ n := by omega
      have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr h
        linarith
      linarith
    · exact Nat.cast_pos.mpr (by omega)
  · apply sq_pos_of_pos
    have : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
      have h : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hrn
      linarith
    exact this

/--
Energy bound from the deficit: for `1 < r`, `r + 1 < n` and `g : Slice n r → [0, 1]` with
`∑ᵢ (1 - αᵢ) ≤ n γ`, `E(g) ≤ (n (n - 1)/(n - r)²) · γ`.

By `energy_profile_upper_deficit`,
`E(g) ≤ ((n-1)/(n (n-r)²)) · n · ∑ᵢ (1 - αᵢ) = ((n-1)/(n-r)²) · ∑ᵢ (1 - αᵢ)`.
-/
lemma _root_.Slice.UniqueTester.energy_via_profile
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ)
    (γ : ℝ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1)
    (h_profile : ∑ i : Fin n, (1 - conditionalMean g i) ≤ n * γ) :
    energy g ≤ energy_profile_const n r * γ := by
  have hrn' : r < n := by omega

  have h_upper := energy_profile_upper_deficit hr hrn' g h_bounded

  -- `((n-1)/(n (n-r)²)) · n = (n-1)/(n-r)²`.
  have h_upper' : energy g ≤ ((n - 1 : ℝ) / (n - r : ℝ) ^ 2) * (∑ i : Fin n, (1 - conditionalMean g i)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
      have h : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hrn'
      linarith
    have hnr_sq_ne : (n - r : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hnr_pos)
    calc energy g
        ≤ ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * n * (∑ i : Fin n, (1 - conditionalMean g i)) := h_upper
      _ = ((n - 1 : ℝ) / (n - r : ℝ) ^ 2) * (∑ i : Fin n, (1 - conditionalMean g i)) := by
          field_simp

  have h_coeff_nonneg : 0 ≤ (n - 1 : ℝ) / (n - r : ℝ) ^ 2 := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have h : 2 ≤ n := by omega
        have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr h
        linarith
      linarith
    · exact sq_nonneg _

  calc energy g
      ≤ ((n - 1 : ℝ) / (n - r : ℝ) ^ 2) * (∑ i : Fin n, (1 - conditionalMean g i)) := h_upper'
    _ ≤ ((n - 1 : ℝ) / (n - r : ℝ) ^ 2) * (n * γ) := by
        apply mul_le_mul_of_nonneg_left h_profile h_coeff_nonneg
    _ = energy_profile_const n r * γ := by
        unfold energy_profile_const
        ring

/--
Energy gap to the aligned star: for `1 < r`, `r + 1 < n`, `g : Slice n r → [0, 1]` with
`∑ᵢ (1 - αᵢ) ≤ n γ`, and any `μ`, `θ`, `j`, there is `C > 0` with
`E(g) - E(alignedStar μ j θ) ≤ C γ`.

The proof takes `C = n (n - 1)/(n - r)²`, which is at most `1/(1 - r/n)²`, and uses
`E(g) ≤ C γ` (`energy_via_profile`) together with `E(alignedStar μ j θ) ≥ 0`; the star itself
plays no further role.
-/
theorem _root_.Slice.UniqueTester.energy_gap_to_aligned_star
    (hr : 1 < r) (hrn : r + 1 < n)
    (g : Slice n r → ℝ)
    (μ : ℝ) (γ : ℝ) (θ : ℝ)
    (j : Fin n)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1)
    (h_profile : ∑ i : Fin n, (1 - conditionalMean g i) ≤ n * γ) :
    let h := alignedStar (n := n) (r := r) μ j θ
    ∃ (C_θ : ℝ), 0 < C_θ ∧
      energy g - energy h ≤ C_θ * γ := by
  intro h

  have hrn' : r < n := by omega

  -- `C = n (n - 1)/(n - r)²`, the constant of `energy_via_profile`.
  let C_θ : ℝ := ((n : ℝ) - 1) * (n : ℝ) / ((n : ℝ) - (r : ℝ)) ^ 2

  have hC_θ_pos : 0 < C_θ := by
    unfold C_θ
    apply div_pos
    · apply mul_pos
      · have : 1 < n := by omega
        have : (0 : ℝ) < (n : ℝ) - 1 := by
          have h : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega : 1 < n)
          linarith
        exact this
      · have : 0 < n := by omega
        exact Nat.cast_pos.mpr this
    · have : r < n := by omega
      have : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
        have h : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega : r < n)
        linarith
      exact sq_pos_of_pos this

  have h_energy_g : energy g ≤ C_θ * γ := energy_via_profile hr hrn g γ h_bounded h_profile

  -- Energy is nonnegative.
  have hr_pos : 0 < r := by omega
  have h_energy_h_nonneg : 0 ≤ energy h := energy_nonneg hr_pos hrn' h

  use C_θ
  constructor
  · exact hC_θ_pos
  · calc energy g - energy h
        ≤ energy g - 0 := by linarith [h_energy_h_nonneg]
      _ = energy g := by ring
      _ ≤ C_θ * γ := h_energy_g

end
