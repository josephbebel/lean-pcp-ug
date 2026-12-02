import Slice.EnergyUpper.Kr2.PairsCardBijection

/-!
# Counting overlap-`(r - 2)` fiber pairs

`count_kr2_pairs`: for `2 < r < n`, the number of ordered pairs of distinct `(r - 1)`-fibers that
share `r - 2` elements is `C(n, r - 2) · (n - r + 2) · (n - r + 1)`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/--
The number of ordered pairs `(F₁, F₂)` of distinct `(r-1)`-fibers with `|F₁ ∩ F₂| = r - 2` is
`C(n, r-2) · (n - r + 2) · (n - r + 1)`: such pairs correspond to triples `(K, a, b)` with
`|K| = r - 2` and distinct `a, b ∉ K`, via `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}`.
-/
lemma _root_.Slice.UniqueTester.count_kr2_pairs (n r : ℕ) (hr : 2 < r) (hrn : r < n) :
    (Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      p.1 ≠ p.2 ∧ (p.1.val ∩ p.2.val).card = r - 2)).card =
    Nat.choose n (r - 2) * (n - r + 2) * (n - r + 1) := by
  classical
  have h_k_bound : r - 2 ≤ r - 1 := by omega
  have union_singleton_inj_left : ∀ {α : Type} [DecidableEq α]
      (K : Finset α) (a b : α), a ∉ K → K ∪ {a} = K ∪ {b} → a = b := by
    intro α _ K a b ha h
    have ha_in : a ∈ K ∪ ({a} : Finset α) := by simp
    have ha_in' : a ∈ K ∪ ({b} : Finset α) := by simpa [h] using ha_in
    have hK_or : a ∈ K ∨ a ∈ ({b} : Finset α) := (Finset.mem_union).1 ha_in'
    have : a ∈ K ∨ a = b := by
      cases hK_or with
      | inl hK => exact Or.inl hK
      | inr hb => exact Or.inr (Finset.mem_singleton.mp hb)
    cases this with
    | inl hK => exact (ha hK).elim
    | inr h_eq => exact h_eq

  -- The condition `F₁ ≠ F₂` is automatic: equal fibers have overlap `r - 1`.

  have h_equiv : Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      p.1 ≠ p.2 ∧ (p.1.val ∩ p.2.val).card = r - 2) =
    Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      (p.1.val ∩ p.2.val).card = r - 2) := by
    ext p
    simp [Finset.mem_filter]
    intro h heq
    rw [heq] at h
    have : (p.2.val ∩ p.2.val).card = p.2.val.card := by
      rw [Finset.inter_self]
    rw [this, p.2.property] at h
    omega

  rw [h_equiv]



  -- There are `C(n, r - 2)` sets `K` with `|K| = r - 2`.
  have h_K_count : (Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)).card =
      Nat.choose n (r - 2) := by
    have h_eq : Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2) =
        Finset.powersetCard (r - 2) (Finset.univ : Finset (Fin n)) := by
      ext K
      simp [Finset.mem_powersetCard]
    rw [h_eq, Finset.card_powersetCard, Finset.card_fin]

  -- For each such `K` there are `(n - r + 2)(n - r + 1)` ordered pairs of distinct `a, b ∉ K`.

  have h_pair_count : ∀ (K : Finset (Fin n)), K.card = r - 2 →
      (Finset.univ.filter (fun (p : Fin n × Fin n) =>
        p.1 ∉ K ∧ p.2 ∉ K ∧ p.1 ≠ p.2)).card = (n - r + 2) * (n - r + 1) := by
    intro K hK
    let compl := Finset.univ \ K
    have h_compl_card : compl.card = n - (r - 2) := by
      have : compl.card = Finset.card Finset.univ - (K ∩ Finset.univ).card := Finset.card_sdiff
      rw [this, Finset.inter_univ, Finset.card_fin, hK]
    have h_compl_size : compl.card = n - r + 2 := by
      rw [h_compl_card]; omega
    have h_filter_eq : Finset.univ.filter (fun (p : Fin n × Fin n) =>
        p.1 ∉ K ∧ p.2 ∉ K ∧ p.1 ≠ p.2) = compl.offDiag := by
      ext p
      simp [compl, Finset.mem_offDiag]
    rw [h_filter_eq, Finset.offDiag_card, h_compl_size]
    have : (n - r + 2) * (n - r + 2) = (n - r + 2) * (n - r + 1) + (n - r + 2) := by
      ring
    omega



  -- Pairs `(F₁, F₂)` correspond to triples `(K, a, b)` with `K = F₁ ∩ F₂`, `F₁ = K ∪ {a}`,
  -- `F₂ = K ∪ {b}` (`kr2_pairs_card_bijection`); group the triples by `K`.
  have h_double_sum : (Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      (p.1.val ∩ p.2.val).card = r - 2)).card =
      ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2),
        (Finset.univ.filter (fun (p : Fin n × Fin n) => p.1 ∉ K ∧ p.2 ∉ K ∧ p.1 ≠ p.2)).card := by


    let lhs_set := Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      (p.1.val ∩ p.2.val).card = r - 2)
    let K_set := Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)

    let rhs_sigma : Finset (Σ K : Finset (Fin n), Fin n × Fin n) :=
      Finset.univ.filter (fun ⟨K, ab⟩ => K.card = r - 2 ∧ ab.1 ∉ K ∧ ab.2 ∉ K ∧ ab.1 ≠ ab.2)

    have h_sigma_eq : rhs_sigma.card =
        ∑ K ∈ K_set, (Finset.univ.filter (fun (p : Fin n × Fin n) => p.1 ∉ K ∧ p.2 ∉ K ∧ p.1 ≠ p.2)).card := by
      have h_card_to_sum : rhs_sigma.card = ∑ x ∈ rhs_sigma, (1 : ℕ) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
      rw [h_card_to_sum]
      -- Partition by the first component `K`
      rw [← Finset.sum_fiberwise_of_maps_to (t := K_set) (g := fun (x : Σ K : Finset (Fin n), Fin n × Fin n) => x.1)]
      · apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        apply Finset.card_bij (fun ⟨K', ab⟩ _ => ab)
        · intro ⟨K', ab⟩ hx
          have hmem : ⟨K', ab⟩ ∈ rhs_sigma.filter (fun x => x.1 = K) := hx
          simp only [Finset.mem_filter] at hmem
          obtain ⟨hmem_sigma, hK'_eq⟩ := hmem
          simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_sigma
          obtain ⟨hK'_card, hab₁, hab₂, hab_ne⟩ := hmem_sigma
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hK'_eq]
          exact ⟨hab₁, hab₂, hab_ne⟩
        · intro ⟨K₁', ab₁⟩ hx₁ ⟨K₂', ab₂⟩ hx₂ hab_eq
          have hmem₁ : ⟨K₁', ab₁⟩ ∈ rhs_sigma.filter (fun x => x.1 = K) := hx₁
          have hmem₂ : ⟨K₂', ab₂⟩ ∈ rhs_sigma.filter (fun x => x.1 = K) := hx₂
          simp only [Finset.mem_filter] at hmem₁ hmem₂
          obtain ⟨_, rfl⟩ := hmem₁
          obtain ⟨_, rfl⟩ := hmem₂
          simp only at hab_eq
          rw [hab_eq]
        · intro ab hab
          refine ⟨⟨K, ab⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            constructor
            · simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
              simp only [K_set, Finset.mem_filter, Finset.mem_univ, true_and] at hK
              exact ⟨hK, hab.1, hab.2.1, hab.2.2⟩
            · trivial
          · rfl
      · intro x hx
        have hmem : x ∈ rhs_sigma := hx
        simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨hcard, _, _, _⟩ := hmem
        simp only [K_set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcard


    have h_bij : lhs_set.card = rhs_sigma.card := by
      exact kr2_pairs_card_bijection n r hr

    calc lhs_set.card
      _ = rhs_sigma.card := h_bij
      _ = ∑ K ∈ K_set, (Finset.univ.filter (fun (p : Fin n × Fin n) => p.1 ∉ K ∧ p.2 ∉ K ∧ p.1 ≠ p.2)).card := h_sigma_eq

  rw [h_double_sum]
  have h_sum_eq : ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2),
        (Finset.univ.filter (fun (p : Fin n × Fin n) => p.1 ∉ K ∧ p.2 ∉ K ∧ p.1 ≠ p.2)).card =
      ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2), (n - r + 2) * (n - r + 1) := by
    apply Finset.sum_congr rfl
    intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    exact h_pair_count K hK

  rw [h_sum_eq, Finset.sum_const]
  rw [h_K_count]
  ring

end
end Slice
