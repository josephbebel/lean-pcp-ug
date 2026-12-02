import Slice.Fourier.Monomial.WeightedSum

/-!
# The Markov operator does not raise degree

The Markov operator of the Johnson walk maps a monomial of degree `d` into the span of monomials
of degree at most `d` (`markovOpLinear_monomial_degree`). For `d ≥ 2` the proof writes
`P[monomial I](S) = monomial I(S) · W(|I ∩ S|)` with `W` quadratic, and reduces products of
centered indicators with `ψ_i² = a ψ_i + b`.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- The Markov operator of the Johnson walk maps a monomial `x_I` of degree `d` into
`polyFilt m k d`, the span of monomials of degree at most `d`.

For `d ≤ 1` this is `markovOpLinear_monomial_degree_le_one`. For `d ≥ 2`, write
`ψ_i = centeredCoordIndicator i` and `σ = ∑_{i ∈ I} ψ_i`. By
`markovOpLinear_monomial_weighted_sum`, `P x_I(S) = x_I(S) · W(|I ∩ S|) / (k(m-k))` with `W`
quadratic, and `|I ∩ S| = σ + dk/m`, so `P x_I = c₀ x_I + c₁ x_I σ + c₂ x_I σ²`. The relation
`ψ_i² = a ψ_i + b` reduces `x_I ψ_i` and `x_I ψ_i ψ_j` (`i, j ∈ I`) to combinations of `x_J`
with `J ⊆ I`. -/
lemma markovOpLinear_monomial_degree (m k d : ℕ) (hk : 0 < k) (hkm : k < m)
    (I : Finset (Fin m)) (hI : I.card = d) :
    markovOpLinear (monomial I : Slice m k → ℝ) ∈ polyFilt m k d := by
  rcases Nat.lt_or_ge d 2 with hd_small | hd_large
  · -- `d ≤ 1`: `x_I` is an eigenfunction.
    have hI_le : I.card ≤ 1 := by omega
    rw [← hI]
    exact markovOpLinear_monomial_degree_le_one m k hk hkm I hI_le
  · -- `d ≥ 2`: show that `P x_I` lies in the span of `{x_J : J ⊆ I}`.
    rw [← hI]
    unfold polyFilt
    rw [Submodule.mem_span]
    intro p hp
    have h_mono_in_p : ∀ J : Finset (Fin m), J.card ≤ I.card → monomial (k := k) J ∈ p := by
      intro J hJ
      apply hp
      exact ⟨J, hJ, rfl⟩
    -- Products reduce by `ψ_i² = a ψ_i + b`: `x_I ψ_i = a x_I + b x_{I∖{i}}` for `i ∈ I`.
    have h_monI : monomial I ∈ p := h_mono_in_p I (le_refl _)


    have h_subset_in_p : ∀ J : Finset (Fin m), J ⊆ I → monomial (k := k) J ∈ p := by
      intro J hJ
      exact h_mono_in_p J (Finset.card_le_card hJ)

    have h_span_subset_p : Submodule.span ℝ {f : Slice m k → ℝ | ∃ J : Finset (Fin m), J ⊆ I ∧ f = monomial (k := k) J} ≤ p := by
      rw [Submodule.span_le]
      intro f ⟨J, hJ_sub, hf⟩
      rw [hf]
      exact h_subset_in_p J hJ_sub

    have h_polyFilt_le_p : polyFilt m k I.card ≤ p := by
      unfold polyFilt
      rw [Submodule.span_le]
      intro f ⟨J, hJ_card, hf⟩
      rw [hf]
      exact h_mono_in_p J hJ_card

    apply h_span_subset_p
    rw [Submodule.mem_span]
    intro q hq

    have h_mono_in_q : ∀ J : Finset (Fin m), J ⊆ I → monomial (k := k) J ∈ q := by
      intro J hJ
      apply hq
      exact ⟨J, hJ, rfl⟩

    have hI_in_q : monomial I ∈ q := h_mono_in_q I (Finset.Subset.refl I)

    have h_span_le_q : Submodule.span ℝ {f : Slice m k → ℝ | ∃ J : Finset (Fin m), J ⊆ I ∧ f = monomial (k := k) J} ≤ q := by
      rw [Submodule.span_le]
      intro f ⟨J, hJ_sub, hf⟩
      rw [hf]
      exact h_mono_in_q J hJ_sub

    have h_mul_psi_in_q : ∀ i ∈ I, (fun S => monomial I S * centeredCoordIndicator i S) ∈ q := by
      intro i hi
      -- `x_I ψ_i = a x_I + b x_{I∖{i}}`.
      let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
      let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
      have h_eq : (fun S => monomial I S * centeredCoordIndicator i S) =
          a • (monomial (k := k) I) + b • (monomial (k := k) (I.erase i)) := by
        ext S : 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h_sq := centeredCoordIndicator_sq m k i
        have h_prod : monomial I S =
            centeredCoordIndicator i S * monomial (I.erase i) S := by
          unfold monomial
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
        have h_sq_val : (centeredCoordIndicator i S) ^ 2 =
            a * centeredCoordIndicator i S + b := by
          have := congrFun h_sq S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        rw [h_prod]
        ring_nf
        rw [h_sq_val]
        ring
      rw [h_eq]
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        exact hI_in_q
      · apply Submodule.smul_mem
        apply h_mono_in_q
        exact Finset.erase_subset i I





    -- The products `x_I ψ_i ψ_j` for `i, j ∈ I` lie in `q`.
    have h_prod_psi_in_q : ∀ i j : Fin m, i ∈ I → j ∈ I →
        (fun S => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) ∈ q := by
      intro i j hi hj
      by_cases h_eq : i = j
      · -- Case `i = j`: use `ψ_i² = a ψ_i + b`.
        subst h_eq
        have h_sq := centeredCoordIndicator_sq m k i
        let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
        let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
        have h_rewrite : (fun S => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator i S) =
            a • (fun S => monomial I S * centeredCoordIndicator i S) + b • monomial (k := k) I := by
          ext S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
            have := congrFun h_sq S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
              a * centeredCoordIndicator i S + b := by
            rw [← sq]; exact h_sq_val
          rw [mul_assoc, h_sq']
          ring
        rw [h_rewrite]
        apply Submodule.add_mem
        · apply Submodule.smul_mem
          exact h_mul_psi_in_q i hi
        · apply Submodule.smul_mem
          exact hI_in_q
      · -- Case `i ≠ j`: reduce `x_I ψ_i`, then `x_{I∖{i}} ψ_j`.
        let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
        let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
        have h_sq := centeredCoordIndicator_sq m k j
        have h_psi_i_eq : ∀ S : Slice m k, monomial I S * centeredCoordIndicator i S =
            a * monomial I S + b * monomial (I.erase i) S := by
          intro S
          have h_prod : monomial I S = centeredCoordIndicator i S * monomial (I.erase i) S := by
            unfold monomial
            rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
          have h_sq_i := centeredCoordIndicator_sq m k i
          have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
            have := congrFun h_sq_i S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
              a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
          rw [h_prod]
          calc centeredCoordIndicator i S * monomial (I.erase i) S * centeredCoordIndicator i S
              = centeredCoordIndicator i S * centeredCoordIndicator i S * monomial (I.erase i) S := by ring
            _ = (a * centeredCoordIndicator i S + b) * monomial (I.erase i) S := by rw [h_sq']
            _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := by ring
            _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := rfl
        have h_rewrite : (fun S : Slice m k => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) =
            a • (fun S : Slice m k => monomial I S * centeredCoordIndicator j S) +
            b • (fun S : Slice m k => monomial (I.erase i) S * centeredCoordIndicator j S) := by
          ext S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 := h_psi_i_eq S
          calc monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S
              = (a * monomial I S + b * monomial (I.erase i) S) * centeredCoordIndicator j S := by
                rw [h1]
            _ = a * (monomial I S * centeredCoordIndicator j S) +
                b * (monomial (I.erase i) S * centeredCoordIndicator j S) := by ring
        rw [h_rewrite]
        apply Submodule.add_mem
        · apply Submodule.smul_mem
          exact h_mul_psi_in_q j hj
        · apply Submodule.smul_mem
          have hj_erase : j ∈ I.erase i := Finset.mem_erase.mpr ⟨fun h => h_eq h.symm, hj⟩
          have h_eq2 : (fun S => monomial (I.erase i) S * centeredCoordIndicator j S) =
              a • monomial (k := k) (I.erase i) + b • monomial (k := k) ((I.erase i).erase j) := by
            ext S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h_prod2 : monomial (I.erase i) S =
                centeredCoordIndicator j S * monomial ((I.erase i).erase j) S := by
              unfold monomial
              rw [mul_comm, Finset.prod_erase_mul (I.erase i) (centeredCoordIndicator · S) hj_erase]
            have h_sq_val : (centeredCoordIndicator j S) ^ 2 = a * centeredCoordIndicator j S + b := by
              have := congrFun h_sq S
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
              linarith
            rw [h_prod2]
            have h_sq' : centeredCoordIndicator j S * centeredCoordIndicator j S =
                a * centeredCoordIndicator j S + b := by rw [← sq]; exact h_sq_val
            calc centeredCoordIndicator j S * monomial ((I.erase i).erase j) S * centeredCoordIndicator j S
                = centeredCoordIndicator j S * centeredCoordIndicator j S * monomial ((I.erase i).erase j) S := by ring
              _ = (a * centeredCoordIndicator j S + b) * monomial ((I.erase i).erase j) S := by rw [h_sq']
              _ = a * (centeredCoordIndicator j S * monomial ((I.erase i).erase j) S) +
                  b * monomial ((I.erase i).erase j) S := by ring
          rw [h_eq2]
          apply Submodule.add_mem
          · apply Submodule.smul_mem
            apply h_mono_in_q
            exact Finset.erase_subset i I
          · apply Submodule.smul_mem
            apply h_mono_in_q
            calc (I.erase i).erase j ⊆ I.erase i := Finset.erase_subset j (I.erase i)
              _ ⊆ I := Finset.erase_subset i I


    apply h_span_le_q




    rw [Submodule.mem_span]
    intro r hr

    have hr_mono : ∀ J : Finset (Fin m), J ⊆ I → monomial (k := k) J ∈ r := by
      intro J hJ
      apply hr
      exact ⟨J, hJ, rfl⟩




    have hI_in_r : monomial I ∈ r := hr_mono I (Finset.Subset.refl I)

    have h_mul_in_r : ∀ i ∈ I, (fun S => monomial I S * centeredCoordIndicator i S) ∈ r := by
      intro i hi
      let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
      let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
      have h_eq : (fun S => monomial I S * centeredCoordIndicator i S) =
          a • monomial (k := k) I + b • monomial (k := k) (I.erase i) := by
        ext S
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h_sq := centeredCoordIndicator_sq m k i
        have h_prod : monomial I S = centeredCoordIndicator i S * monomial (I.erase i) S := by
          unfold monomial
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
        have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
          have := congrFun h_sq S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        rw [h_prod]
        have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
            a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
        calc centeredCoordIndicator i S * monomial (I.erase i) S * centeredCoordIndicator i S
            = centeredCoordIndicator i S * centeredCoordIndicator i S * monomial (I.erase i) S := by ring
          _ = (a * centeredCoordIndicator i S + b) * monomial (I.erase i) S := by rw [h_sq']
          _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := by ring
      rw [h_eq]
      apply Submodule.add_mem
      · apply Submodule.smul_mem; exact hI_in_r
      · apply Submodule.smul_mem; apply hr_mono; exact Finset.erase_subset i I

    have h_prod_in_r : ∀ i j : Fin m, i ∈ I → j ∈ I →
        (fun S => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) ∈ r := by
      intro i j hi hj
      by_cases h_eq : i = j
      · subst h_eq
        let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
        let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
        have h_sq := centeredCoordIndicator_sq m k i
        have h_rewrite : (fun S => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator i S) =
            a • (fun S => monomial I S * centeredCoordIndicator i S) + b • monomial (k := k) I := by
          ext S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
            have := congrFun h_sq S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
              a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
          rw [mul_assoc, h_sq']
          ring
        rw [h_rewrite]
        apply Submodule.add_mem
        · apply Submodule.smul_mem; exact h_mul_in_r i hi
        · apply Submodule.smul_mem; exact hI_in_r
      · let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
        let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
        have h_sq := centeredCoordIndicator_sq m k j
        have h_psi_i_eq : ∀ S : Slice m k, monomial I S * centeredCoordIndicator i S =
            a * monomial I S + b * monomial (I.erase i) S := by
          intro S
          have h_prod : monomial I S = centeredCoordIndicator i S * monomial (I.erase i) S := by
            unfold monomial
            rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
          have h_sq_i := centeredCoordIndicator_sq m k i
          have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
            have := congrFun h_sq_i S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
              a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
          calc monomial I S * centeredCoordIndicator i S
              = (centeredCoordIndicator i S * monomial (I.erase i) S) * centeredCoordIndicator i S := by rw [h_prod]
            _ = centeredCoordIndicator i S * monomial (I.erase i) S * centeredCoordIndicator i S := by rfl
            _ = centeredCoordIndicator i S * centeredCoordIndicator i S * monomial (I.erase i) S := by ring
            _ = (a * centeredCoordIndicator i S + b) * monomial (I.erase i) S := by rw [h_sq']
            _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := by ring
            _ = a * monomial I S + b * monomial (I.erase i) S := by rw [← h_prod]
        have h_rewrite : (fun S : Slice m k => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) =
            a • (fun S : Slice m k => monomial I S * centeredCoordIndicator j S) +
            b • (fun S : Slice m k => monomial (I.erase i) S * centeredCoordIndicator j S) := by
          ext S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 := h_psi_i_eq S
          calc monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S
              = (a * monomial I S + b * monomial (I.erase i) S) * centeredCoordIndicator j S := by rw [h1]
            _ = a * (monomial I S * centeredCoordIndicator j S) +
                b * (monomial (I.erase i) S * centeredCoordIndicator j S) := by ring
        rw [h_rewrite]
        apply Submodule.add_mem
        · apply Submodule.smul_mem; exact h_mul_in_r j hj
        · apply Submodule.smul_mem
          have hj_erase : j ∈ I.erase i := Finset.mem_erase.mpr ⟨Ne.symm h_eq, hj⟩
          have h_eq2 : (fun S => monomial (I.erase i) S * centeredCoordIndicator j S) =
              a • monomial (k := k) (I.erase i) + b • monomial (k := k) ((I.erase i).erase j) := by
            ext S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h_prod2 : monomial (I.erase i) S =
                centeredCoordIndicator j S * monomial ((I.erase i).erase j) S := by
              unfold monomial
              rw [mul_comm, Finset.prod_erase_mul (I.erase i) (centeredCoordIndicator · S) hj_erase]
            have h_sq_val : (centeredCoordIndicator j S) ^ 2 = a * centeredCoordIndicator j S + b := by
              have := congrFun h_sq S
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
              linarith
            have h_sq' : centeredCoordIndicator j S * centeredCoordIndicator j S =
                a * centeredCoordIndicator j S + b := by rw [← sq]; exact h_sq_val
            calc monomial (I.erase i) S * centeredCoordIndicator j S
                = (centeredCoordIndicator j S * monomial ((I.erase i).erase j) S) * centeredCoordIndicator j S := by rw [h_prod2]
              _ = centeredCoordIndicator j S * monomial ((I.erase i).erase j) S * centeredCoordIndicator j S := by rfl
              _ = centeredCoordIndicator j S * centeredCoordIndicator j S * monomial ((I.erase i).erase j) S := by ring
              _ = (a * centeredCoordIndicator j S + b) * monomial ((I.erase i).erase j) S := by rw [h_sq']
              _ = a * (centeredCoordIndicator j S * monomial ((I.erase i).erase j) S) +
                  b * monomial ((I.erase i).erase j) S := by ring
              _ = a * monomial (I.erase i) S + b * monomial ((I.erase i).erase j) S := by rw [← h_prod2]
          rw [h_eq2]
          apply Submodule.add_mem
          · apply Submodule.smul_mem; apply hr_mono; exact Finset.erase_subset i I
          · apply Submodule.smul_mem; apply hr_mono
            calc (I.erase i).erase j ⊆ I.erase i := Finset.erase_subset j (I.erase i)
              _ ⊆ I := Finset.erase_subset i I


    have h_sum_linear : (fun S : Slice m k => ∑ i ∈ I, monomial I S * centeredCoordIndicator i S) ∈ r := by
      have h_eq : (fun S : Slice m k => ∑ i ∈ I, monomial I S * centeredCoordIndicator i S) =
          ∑ i ∈ I, (fun S : Slice m k => monomial I S * centeredCoordIndicator i S) := by
        ext S; simp [Finset.sum_apply]
      rw [h_eq]
      apply Submodule.sum_mem
      intro i hi
      exact h_mul_in_r i hi

    have h_sum_quadratic : (fun S : Slice m k => ∑ i ∈ I, ∑ j ∈ I,
        monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) ∈ r := by
      have h_eq : (fun S : Slice m k => ∑ i ∈ I, ∑ j ∈ I,
          monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) =
          ∑ i ∈ I, ∑ j ∈ I, (fun S : Slice m k => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) := by
        ext S; simp [Finset.sum_apply]
      rw [h_eq]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.sum_mem
      intro j hj
      exact h_prod_in_r i j hi hj
    have h_powerset_mem : ∀ J ∈ I.powerset, monomial (k := k) J ∈ r := by
      intro J hJ
      apply hr_mono
      exact Finset.mem_powerset.mp hJ
    have h_span_le_r : Submodule.span ℝ {f : Slice m k → ℝ | ∃ J : Finset (Fin m), J ⊆ I ∧ f = monomial (k := k) J} ≤ r := by
      rw [Submodule.span_le]
      intro f ⟨J, hJ_sub, hf⟩
      rw [hf]
      exact hr_mono J hJ_sub

    apply h_span_le_r

    rw [Submodule.mem_span]
    intro s hs

    have hs_mono : ∀ J ⊆ I, monomial (k := k) J ∈ s := by
      intro J hJ
      apply hs
      exact ⟨J, hJ, rfl⟩
    have hI_s : monomial (k := k) I ∈ s := hs_mono I (Finset.Subset.refl I)

    have h_mul_s : ∀ i ∈ I, (fun S => monomial I S * centeredCoordIndicator i S) ∈ s := by
      intro i hi
      let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
      let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
      have h_eq : (fun S => monomial I S * centeredCoordIndicator i S) =
          a • monomial (k := k) I + b • monomial (k := k) (I.erase i) := by
        ext S
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h_sq := centeredCoordIndicator_sq m k i
        have h_prod : monomial I S = centeredCoordIndicator i S * monomial (I.erase i) S := by
          unfold monomial
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
        have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
          have := congrFun h_sq S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
            a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
        calc monomial I S * centeredCoordIndicator i S
            = (centeredCoordIndicator i S * monomial (I.erase i) S) * centeredCoordIndicator i S := by rw [h_prod]
          _ = centeredCoordIndicator i S * monomial (I.erase i) S * centeredCoordIndicator i S := by rfl
          _ = centeredCoordIndicator i S * centeredCoordIndicator i S * monomial (I.erase i) S := by ring
          _ = (a * centeredCoordIndicator i S + b) * monomial (I.erase i) S := by rw [h_sq']
          _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := by ring
          _ = a * monomial I S + b * monomial (I.erase i) S := by rw [← h_prod]
      rw [h_eq]
      apply Submodule.add_mem
      · apply Submodule.smul_mem; exact hI_s
      · apply Submodule.smul_mem; apply hs_mono; exact Finset.erase_subset i I

    have h_s_span : Submodule.span ℝ {f : Slice m k → ℝ | ∃ J, J ⊆ I ∧ f = monomial (k := k) J} ≤ s := by
      rw [Submodule.span_le]
      intro f ⟨J, hJ, hf⟩
      rw [hf]
      exact hs_mono J hJ

    have h_prod_s : ∀ i j : Fin m, i ∈ I → j ∈ I →
        (fun S => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) ∈
        Submodule.span ℝ {f : Slice m k → ℝ | ∃ J, J ⊆ I ∧ f = monomial (k := k) J} := by
      intro i j hi hj
      by_cases h_eq : i = j
      · subst h_eq
        let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
        let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
        have h_sq := centeredCoordIndicator_sq m k i
        have h_rewrite : (fun S => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator i S) =
            a • (fun S => monomial I S * centeredCoordIndicator i S) + b • monomial (k := k) I := by
          ext S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
            have := congrFun h_sq S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
              a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
          rw [mul_assoc, h_sq']
          ring
        rw [h_rewrite]
        apply Submodule.add_mem
        · apply Submodule.smul_mem
          have h_eq2 : (fun S => monomial I S * centeredCoordIndicator i S) =
              a • monomial (k := k) I + b • monomial (k := k) (I.erase i) := by
            ext S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h_prod : monomial I S = centeredCoordIndicator i S * monomial (I.erase i) S := by
              unfold monomial
              rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
            have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
              have := congrFun h_sq S
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
              linarith
            have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
                a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
            calc monomial I S * centeredCoordIndicator i S
                = (centeredCoordIndicator i S * monomial (I.erase i) S) * centeredCoordIndicator i S := by rw [h_prod]
              _ = centeredCoordIndicator i S * centeredCoordIndicator i S * monomial (I.erase i) S := by ring
              _ = (a * centeredCoordIndicator i S + b) * monomial (I.erase i) S := by rw [h_sq']
              _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := by ring
              _ = a * monomial I S + b * monomial (I.erase i) S := by rw [← h_prod]
          rw [h_eq2]
          apply Submodule.add_mem
          · apply Submodule.smul_mem
            apply Submodule.subset_span
            exact ⟨I, Finset.Subset.refl I, rfl⟩
          · apply Submodule.smul_mem
            apply Submodule.subset_span
            exact ⟨I.erase i, Finset.erase_subset i I, rfl⟩
        · apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨I, Finset.Subset.refl I, rfl⟩
      · let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
        let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
        have h_sq := centeredCoordIndicator_sq m k j
        have h_psi_i_eq : ∀ S : Slice m k, monomial I S * centeredCoordIndicator i S =
            a * monomial I S + b * monomial (I.erase i) S := by
          intro S
          have h_prod : monomial I S = centeredCoordIndicator i S * monomial (I.erase i) S := by
            unfold monomial
            rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
          have h_sq_i := centeredCoordIndicator_sq m k i
          have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
            have := congrFun h_sq_i S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
              a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
          calc monomial I S * centeredCoordIndicator i S
              = (centeredCoordIndicator i S * monomial (I.erase i) S) * centeredCoordIndicator i S := by rw [h_prod]
            _ = centeredCoordIndicator i S * centeredCoordIndicator i S * monomial (I.erase i) S := by ring
            _ = (a * centeredCoordIndicator i S + b) * monomial (I.erase i) S := by rw [h_sq']
            _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := by ring
            _ = a * monomial I S + b * monomial (I.erase i) S := by rw [← h_prod]
        have h_rewrite : (fun S : Slice m k => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) =
            a • (fun S : Slice m k => monomial I S * centeredCoordIndicator j S) +
            b • (fun S : Slice m k => monomial (I.erase i) S * centeredCoordIndicator j S) := by
          ext S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 := h_psi_i_eq S
          calc monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S
              = (a * monomial I S + b * monomial (I.erase i) S) * centeredCoordIndicator j S := by rw [h1]
            _ = a * (monomial I S * centeredCoordIndicator j S) +
                b * (monomial (I.erase i) S * centeredCoordIndicator j S) := by ring
        rw [h_rewrite]
        apply Submodule.add_mem
        · apply Submodule.smul_mem
          have h_eq2 : (fun S => monomial I S * centeredCoordIndicator j S) =
              a • monomial (k := k) I + b • monomial (k := k) (I.erase j) := by
            ext S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h_prod : monomial I S = centeredCoordIndicator j S * monomial (I.erase j) S := by
              unfold monomial
              rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hj]
            have h_sq_j := centeredCoordIndicator_sq m k j
            have h_sq_val : (centeredCoordIndicator j S) ^ 2 = a * centeredCoordIndicator j S + b := by
              have := congrFun h_sq_j S
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
              linarith
            have h_sq' : centeredCoordIndicator j S * centeredCoordIndicator j S =
                a * centeredCoordIndicator j S + b := by rw [← sq]; exact h_sq_val
            calc monomial I S * centeredCoordIndicator j S
                = (centeredCoordIndicator j S * monomial (I.erase j) S) * centeredCoordIndicator j S := by rw [h_prod]
              _ = centeredCoordIndicator j S * centeredCoordIndicator j S * monomial (I.erase j) S := by ring
              _ = (a * centeredCoordIndicator j S + b) * monomial (I.erase j) S := by rw [h_sq']
              _ = a * (centeredCoordIndicator j S * monomial (I.erase j) S) + b * monomial (I.erase j) S := by ring
              _ = a * monomial I S + b * monomial (I.erase j) S := by rw [← h_prod]
          rw [h_eq2]
          apply Submodule.add_mem
          · apply Submodule.smul_mem; apply Submodule.subset_span; exact ⟨I, Finset.Subset.refl I, rfl⟩
          · apply Submodule.smul_mem; apply Submodule.subset_span; exact ⟨I.erase j, Finset.erase_subset j I, rfl⟩
        · apply Submodule.smul_mem
          have hj_erase : j ∈ I.erase i := Finset.mem_erase.mpr ⟨fun h => h_eq h.symm, hj⟩
          have h_eq2 : (fun S => monomial (I.erase i) S * centeredCoordIndicator j S) =
              a • monomial (k := k) (I.erase i) + b • monomial (k := k) ((I.erase i).erase j) := by
            ext S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h_prod2 : monomial (I.erase i) S =
                centeredCoordIndicator j S * monomial ((I.erase i).erase j) S := by
              unfold monomial
              rw [mul_comm, Finset.prod_erase_mul (I.erase i) (centeredCoordIndicator · S) hj_erase]
            have h_sq_val : (centeredCoordIndicator j S) ^ 2 = a * centeredCoordIndicator j S + b := by
              have := congrFun h_sq S
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
              linarith
            have h_sq' : centeredCoordIndicator j S * centeredCoordIndicator j S =
                a * centeredCoordIndicator j S + b := by rw [← sq]; exact h_sq_val
            calc monomial (I.erase i) S * centeredCoordIndicator j S
                = (centeredCoordIndicator j S * monomial ((I.erase i).erase j) S) * centeredCoordIndicator j S := by rw [h_prod2]
              _ = centeredCoordIndicator j S * centeredCoordIndicator j S * monomial ((I.erase i).erase j) S := by ring
              _ = (a * centeredCoordIndicator j S + b) * monomial ((I.erase i).erase j) S := by rw [h_sq']
              _ = a * (centeredCoordIndicator j S * monomial ((I.erase i).erase j) S) +
                  b * monomial ((I.erase i).erase j) S := by ring
              _ = a * monomial (I.erase i) S + b * monomial ((I.erase i).erase j) S := by rw [← h_prod2]
          rw [h_eq2]
          apply Submodule.add_mem
          · apply Submodule.smul_mem; apply Submodule.subset_span; exact ⟨I.erase i, Finset.erase_subset i I, rfl⟩
          · apply Submodule.smul_mem; apply Submodule.subset_span
            exact ⟨(I.erase i).erase j, Finset.Subset.trans (Finset.erase_subset j _) (Finset.erase_subset i I), rfl⟩

    -- The linear sum `∑_i x_I ψ_i` lies in the span.
    have h_sum_linear_span : (fun S : Slice m k => ∑ i ∈ I, monomial I S * centeredCoordIndicator i S) ∈
        Submodule.span ℝ {f : Slice m k → ℝ | ∃ J, J ⊆ I ∧ f = monomial (k := k) J} := by
      have h_eq : (fun S : Slice m k => ∑ i ∈ I, monomial I S * centeredCoordIndicator i S) =
          ∑ i ∈ I, (fun S : Slice m k => monomial I S * centeredCoordIndicator i S) := by
        ext S; simp [Finset.sum_apply]
      rw [h_eq]
      apply Submodule.sum_mem
      intro i hi
      let a : ℝ := 1 - 2 * (k : ℝ) / (m : ℝ)
      let b : ℝ := (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))
      have h_eq2 : (fun S => monomial I S * centeredCoordIndicator i S) =
          a • monomial (k := k) I + b • monomial (k := k) (I.erase i) := by
        ext S
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h_sq := centeredCoordIndicator_sq m k i
        have h_prod : monomial I S = centeredCoordIndicator i S * monomial (I.erase i) S := by
          unfold monomial
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hi]
        have h_sq_val : (centeredCoordIndicator i S) ^ 2 = a * centeredCoordIndicator i S + b := by
          have := congrFun h_sq S
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        have h_sq' : centeredCoordIndicator i S * centeredCoordIndicator i S =
            a * centeredCoordIndicator i S + b := by rw [← sq]; exact h_sq_val
        calc monomial I S * centeredCoordIndicator i S
            = (centeredCoordIndicator i S * monomial (I.erase i) S) * centeredCoordIndicator i S := by rw [h_prod]
          _ = centeredCoordIndicator i S * centeredCoordIndicator i S * monomial (I.erase i) S := by ring
          _ = (a * centeredCoordIndicator i S + b) * monomial (I.erase i) S := by rw [h_sq']
          _ = a * (centeredCoordIndicator i S * monomial (I.erase i) S) + b * monomial (I.erase i) S := by ring
          _ = a * monomial I S + b * monomial (I.erase i) S := by rw [← h_prod]
      rw [h_eq2]
      apply Submodule.add_mem
      · apply Submodule.smul_mem; apply Submodule.subset_span; exact ⟨I, Finset.Subset.refl I, rfl⟩
      · apply Submodule.smul_mem; apply Submodule.subset_span; exact ⟨I.erase i, Finset.erase_subset i I, rfl⟩

    -- The quadratic sum `∑_{i,j} x_I ψ_i ψ_j` lies in the span.
    have h_sum_quadratic_span : (fun S : Slice m k => ∑ i ∈ I, ∑ j ∈ I,
        monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) ∈
        Submodule.span ℝ {f : Slice m k → ℝ | ∃ J, J ⊆ I ∧ f = monomial (k := k) J} := by
      have h_eq : (fun S : Slice m k => ∑ i ∈ I, ∑ j ∈ I,
          monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) =
          ∑ i ∈ I, ∑ j ∈ I, (fun S : Slice m k => monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) := by
        ext S; simp [Finset.sum_apply]
      rw [h_eq]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.sum_mem
      intro j hj
      exact h_prod_s i j hi hj

    have hI_in_span : monomial (k := k) I ∈
        Submodule.span ℝ {f : Slice m k → ℝ | ∃ J, J ⊆ I ∧ f = monomial (k := k) J} := by
      apply Submodule.subset_span
      exact ⟨I, Finset.Subset.refl I, rfl⟩

    -- `ψ_i(S)` takes the values `ψ_plus = 1 - k/m` (for `i ∈ S`) and `ψ_minus = -k/m`.
    let ψ_plus : ℝ := 1 - (k : ℝ) / (m : ℝ)
    let ψ_minus : ℝ := -((k : ℝ) / (m : ℝ))

    have hm_pos : (0 : ℝ) < m := by norm_cast; omega
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hk_pos : (0 : ℝ) < k := by norm_cast
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hmk_pos : (0 : ℝ) < m - k := by
      have h1 : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
      linarith
    have hmk_ne : ((m : ℝ) - k) ≠ 0 := ne_of_gt hmk_pos

    have hψ_plus_ne : ψ_plus ≠ 0 := psi_plus_ne_zero hkm

    have hψ_minus_ne : ψ_minus ≠ 0 := psi_minus_ne_zero hk (Nat.lt_of_le_of_lt (Nat.zero_le k) hkm)

    have h_ratio_minus_plus : ψ_minus / ψ_plus = -(k : ℝ) / (m - k) := by
      simp only [ψ_minus, ψ_plus]
      field_simp [hm_ne]

    have h_ratio_plus_minus : ψ_plus / ψ_minus = -((m : ℝ) - k) / k := by
      simp only [ψ_minus, ψ_plus]
      field_simp [hm_ne]

    apply h_s_span

    -- It suffices to write `P x_I = c₀ x_I + c₁ ∑_i x_I ψ_i + c₂ ∑_{i,j} x_I ψ_i ψ_j`.
    suffices h_form : ∃ c₀ c₁ c₂ : ℝ,
        markovOpLinear (monomial (k := k) I) =
        c₀ • monomial (k := k) I +
        c₁ • (fun S => ∑ i ∈ I, monomial I S * centeredCoordIndicator i S) +
        c₂ • (fun S => ∑ i ∈ I, ∑ j ∈ I, monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) by
      obtain ⟨c₀, c₁, c₂, h_eq⟩ := h_form
      rw [h_eq]
      apply Submodule.add_mem
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ c₀ hI_in_span
      · exact Submodule.smul_mem _ c₁ h_sum_linear_span
      · exact Submodule.smul_mem _ c₂ h_sum_quadratic_span

    classical
    by_cases hI_empty : I = ∅
    · -- `I = ∅`: `x_∅ = 1` and `P 1 = 1`.
      subst hI_empty
      use 1, 0, 0
      ext S
      simp only [Finset.sum_empty, monomial, Finset.prod_empty,
                 Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, one_mul]
      simp only [markovOpLinear, LinearMap.coe_mk, AddHom.coe_mk]
      have h_mono_one : ∀ T : Slice m k, monomial (k := k) ∅ T = 1 := fun T => by
        simp only [monomial, Finset.prod_empty]
      simp_rw [h_mono_one]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.card_attach, card_transitions S]
      field_simp
      rw [Nat.cast_mul, Nat.cast_sub hkm.le]
    · -- `I ≠ ∅`: `P x_I(S) = x_I(S) W(s) / (k(m-k))` with `s = |I ∩ S|` and
      -- `W(s) = s(d-s) + (k-s)(m-k-d+s) + r s(m-k-d+s) + r'(k-s)(d-s)`, `r = -k/(m-k)`,
      -- `r' = -(m-k)/k`. Since `s = σ + dk/m`, `W(s)` is quadratic in `σ`.

      have h_exists_poly : ∃ (c₀ c₁ c₂ : ℝ), ∀ (S : Slice m k),
          markovOpLinear (monomial (k := k) I) S =
          c₀ * monomial I S + c₁ * (∑ i ∈ I, monomial I S * centeredCoordIndicator i S) +
          c₂ * (∑ i ∈ I, ∑ j ∈ I, monomial I S * centeredCoordIndicator i S * centeredCoordIndicator j S) := by
        -- `W(s) = A₀ + A₁ s + A₂ s²`.
        let r : ℝ := ψ_minus / ψ_plus   -- = -k/(m-k)
        let r' : ℝ := ψ_plus / ψ_minus  -- = -(m-k)/k
        let d_val : ℝ := (I.card : ℝ)
        let kmk : ℝ := (k : ℝ) * ((m : ℝ) - k)

        let A₂ : ℝ := -2 + r + r'
        let A₁ : ℝ := 2 * d_val + 2 * k - m + r * (m - k - d_val) - r' * (k + d_val)
        let A₀ : ℝ := k * (m - k) - m * d_val

        -- `|I ∩ S| = σ + shift` with `σ = ∑_{i ∈ I} ψ_i(S)`.
        let shift : ℝ := d_val * k / m

        -- Substituting `s = σ + shift` into `W(s) / (k(m-k))` gives `c₀ + c₁ σ + c₂ σ²`.
        let c₂ : ℝ := A₂ / kmk
        let c₁ : ℝ := (A₁ + 2 * A₂ * shift) / kmk
        let c₀ : ℝ := (A₀ + A₁ * shift + A₂ * shift ^ 2) / kmk

        use c₀, c₁, c₂
        intro S


        let σ : ℝ := ∑ i ∈ I, centeredCoordIndicator i S

        -- `σ² = ∑_i ∑_j ψ_i ψ_j`.
        have h_σ_sq : σ ^ 2 = ∑ i ∈ I, ∑ j ∈ I,
            centeredCoordIndicator i S * centeredCoordIndicator j S := by
          simp only [sq]
          exact Finset.sum_mul_sum I I _ _

        -- `1_{i ∈ S} = ψ_i(S) + k/m`.
        have h_ind_to_psi : ∀ i ∈ I, (if i ∈ S.val then (1 : ℝ) else 0) =
                              centeredCoordIndicator i S + (k : ℝ) / m := by
          intro i _
          unfold centeredCoordIndicator coordIndicator
          by_cases hi : i ∈ S.val <;> simp [hi]





        have h_rhs_factor : c₀ * monomial I S +
            c₁ * (∑ i ∈ I, monomial I S * centeredCoordIndicator i S) +
            c₂ * (∑ i ∈ I, ∑ j ∈ I, monomial I S * centeredCoordIndicator i S *
                                    centeredCoordIndicator j S) =
            monomial I S * (c₀ + c₁ * σ + c₂ * σ ^ 2) := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, h_σ_sq]
          ring



        -- Use markovOpLinear_monomial_weighted_sum to factor the LHS
        have h_lhs := markovOpLinear_monomial_weighted_sum m k hk hkm I S





        rw [h_lhs, h_rhs_factor]

        -- Cancel `x_I(S)` when it is nonzero.
        by_cases hmon : monomial I S = 0
        · simp [hmon]
        ·

          -- `|I ∩ S| = σ + dk/m`.
          have h_s_eq_sigma_shift : ((I ∩ S.val).card : ℝ) = σ + shift := by
            have h_sum : (↑(I ∩ S.val).card : ℝ) = ∑ i ∈ I, if i ∈ S.val then 1 else 0 := by
              conv_lhs => rw [← Finset.filter_mem_eq_inter]
              rw [Finset.card_filter]
              simp only [Nat.cast_sum]
              apply Finset.sum_congr rfl
              intro i _; split_ifs <;> simp
            rw [h_sum]
            have h_expand : ∑ i ∈ I, (if i ∈ S.val then (1 : ℝ) else 0) =
                            ∑ i ∈ I, (centeredCoordIndicator i S + k / m) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact h_ind_to_psi i hi
            rw [h_expand, Finset.sum_add_distrib, Finset.sum_const]
            simp only [nsmul_eq_mul, σ, shift, d_val, Finset.card_eq_sum_ones,
                       Nat.cast_sum, Nat.cast_one]
            ring


          have hkmk_ne : kmk ≠ 0 := by
            simp only [kmk]
            apply mul_ne_zero
            · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
            · have h_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) :=
                sub_pos.mpr (by exact_mod_cast hkm)
              exact ne_of_gt h_pos

          simp only [c₀, c₁, c₂, A₀, A₁, A₂, shift, d_val, kmk, r, r', ψ_plus, ψ_minus]
          rw [h_s_eq_sigma_shift]
          simp only [σ]

          have hk_real : (k : ℝ) ≠ 0 := by
            have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
            linarith
          have hm_pos : 0 < m := Nat.lt_of_lt_of_le hk hkm.le
          have hm_real : (m : ℝ) ≠ 0 := by
            have : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
            linarith
          have hmk_real : (m : ℝ) - k ≠ 0 := by
            have h : (k : ℝ) < m := Nat.cast_lt.mpr hkm
            linarith
          have h_neg : -(k : ℝ) + m ≠ 0 := by
            have h : (k : ℝ) < m := Nat.cast_lt.mpr hkm
            linarith
          have h_kmk2 : (k : ℝ) * m - k ^ 2 ≠ 0 := by
            rw [sq, ← mul_sub]
            exact mul_ne_zero hk_real hmk_real

          -- Clear denominators; what remains is a polynomial identity.
          simp only [shift, d_val]
          field_simp [hk_real, hm_real, hmk_real, h_neg, h_kmk2]
          ring
      obtain ⟨c₀, c₁, c₂, h_eq⟩ := h_exists_poly
      use c₀, c₁, c₂
      ext S
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact h_eq S


end Slice.Fourier
