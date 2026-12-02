import Slice.EnergyUpper.Kr2.Context

/-!
# Complements of `(r - 2)`-sets

For `2 < r < n` and `|K| = r - 2`, the complement of `K` in `Fin n` has `N + 1` elements,
`N = n - r + 1` (`kr2_compK_card`), so the number of triples `(K, a, b)` with `a, b ∉ K`,
`a ≠ b` is `C(n, r - 2) · (N + 1) · N` (`kr2_pairs_count`).
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For `2 < r < n` and `|K| = r - 2`, the complement `Fin n \ K` has `N + 1` elements, where
`N = n - r + 1`. This is the set from which the two extra elements `a`, `b` of an
`(r - 2)`-overlap pair are chosen. -/
lemma _root_.Slice.UniqueTester.kr2_compK_card {n r : ℕ} {K : Finset (Fin n)}
    (hr : 2 < r) (hrn : r < n) (hK : K.card = r - 2) :
    let N := n - r + 1
    (Finset.univ \ K).card = N + 1 := by
  intro N
  have h1 : (Finset.univ \ K).card = Finset.card Finset.univ - (K ∩ Finset.univ).card := Finset.card_sdiff
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h1
  rw [h1, hK]
  omega

/-- `kr2_compK_card` with the bounds `2 < r < n` taken from a `SliceContext`. -/
lemma _root_.Slice.UniqueTester.kr2_compK_card' {n r : ℕ} {K : Finset (Fin n)}
    (ctx : SliceContext n r) (hK : K.card = r - 2) :
    (Finset.univ \ K).card = n - r + 1 + 1 := by
  exact kr2_compK_card ctx.hr ctx.hrn hK

/-- For `2 < r < n`, the number of triples `(K, a, b)` with `|K| = r - 2`, `a, b ∉ K` and
`a ≠ b` is `C(n, r - 2) · (N + 1) · N`, where `N = n - r + 1`. -/
lemma _root_.Slice.UniqueTester.kr2_pairs_count
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n) :
    let N := n - r + 1
    (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
      if K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then (1 : ℝ) else 0)
    = (Nat.choose n (r - 2) : ℝ) * ((N + 1) * N : ℝ) := by
  intro N
  classical
  have h_card_eq : (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
      if K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then (1 : ℝ) else 0)
    = (Finset.univ.sigma (fun K : Finset (Fin n) =>
        Finset.univ.sigma (fun a : Fin n =>
          (Finset.univ : Finset (Fin n)).filter (fun b =>
            K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b)))).card := by
    simp_rw [Finset.sum_boole]
    norm_cast
    simp only [Finset.card_sigma]

  rw [h_card_eq]

  -- There are `C(n, r - 2)` choices of `K`.
  have h_K_count : (Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)).card
                  = Nat.choose n (r - 2) := by
    have h_eq : Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)
               = Finset.powersetCard (r - 2) (Finset.univ : Finset (Fin n)) := by
      ext K
      simp [Finset.mem_powersetCard, Finset.subset_univ]
    rw [h_eq, Finset.card_powersetCard]
    simp [Fintype.card_fin]

  -- For each K with |K| = r-2, compK has cardinality N+1
  have h_compK_card : ∀ K : Finset (Fin n), K.card = r - 2 →
      (Finset.univ \ K).card = N + 1 := by
    intro K hK
    show (Finset.univ \ K).card = N + 1
    convert kr2_compK_card hr hrn hK

  -- Count ordered pairs (a, b) in compK with a ≠ b
  have h_pair_count : ∀ K : Finset (Fin n), K.card = r - 2 →
      (Finset.univ.sigma (fun a : Fin n =>
        (Finset.univ : Finset (Fin n)).filter (fun b =>
          a ∉ K ∧ b ∉ K ∧ a ≠ b))).card = (N + 1) * N := by
    intro K hK
    let compK := Finset.univ \ K
    have h_compK : compK.card = N + 1 := h_compK_card K hK

    have h_eq : (Finset.univ.sigma (fun a : Fin n =>
        (Finset.univ : Finset (Fin n)).filter (fun b =>
          a ∉ K ∧ b ∉ K ∧ a ≠ b)))
      = compK.sigma (fun a => compK.filter (fun b => a ≠ b)) := by
      ext ⟨a, b⟩
      simp [compK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_sdiff]

    rw [h_eq, Finset.card_sigma]
    have h_sum : ∑ a ∈ compK, (compK.filter (fun b => a ≠ b)).card
                = ∑ a ∈ compK, N := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have : compK.filter (fun b => a ≠ b) = compK.erase a := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro ⟨hb, hab⟩
          exact ⟨Ne.symm hab, hb⟩
        · intro ⟨hab, hb⟩
          exact ⟨hb, Ne.symm hab⟩
      rw [this, Finset.card_erase_of_mem ha, h_compK]
      omega

    rw [h_sum, Finset.sum_const]
    simp only [h_compK]
    rw [nsmul_eq_mul]
    norm_cast

  -- Sum the `(N + 1) N` pairs over the `C(n, r - 2)` sets `K`.
  have h_sigma_eq : (Finset.univ.sigma (fun K : Finset (Fin n) =>
      Finset.univ.sigma (fun a : Fin n =>
        (Finset.univ : Finset (Fin n)).filter (fun b =>
          K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b))))
    = (Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)).sigma (fun K =>
      Finset.univ.sigma (fun a : Fin n =>
        (Finset.univ : Finset (Fin n)).filter (fun b =>
          a ∉ K ∧ b ∉ K ∧ a ≠ b))) := by
    ext ⟨K, ⟨a, b⟩⟩
    simp [Finset.mem_sigma, Finset.mem_filter]

  rw [h_sigma_eq, Finset.card_sigma]
  let KSet := Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)
  have h_sum_eq : ∑ K ∈ KSet,
      (Finset.univ.sigma (fun a : Fin n =>
        (Finset.univ : Finset (Fin n)).filter (fun b =>
          a ∉ (K : Finset (Fin n)) ∧ b ∉ (K : Finset (Fin n)) ∧ a ≠ b))).card
    = ∑ K ∈ KSet, ((N + 1) * N : ℕ) := by
    refine Finset.sum_congr rfl (fun K hK => ?_)
    have hK_card : (K : Finset (Fin n)).card = r - 2 := by
      simp only [KSet, Finset.mem_filter] at hK
      exact hK.2
    exact h_pair_count (K : Finset (Fin n)) hK_card

  rw [h_sum_eq, Finset.sum_const]
  have : KSet.card = Nat.choose n (r - 2) := h_K_count
  simp only [this]
  norm_cast

end
end Slice
