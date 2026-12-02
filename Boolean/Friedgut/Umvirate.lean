import Boolean.Friedgut.Basics
import Boolean.Friedgut.KindlerSafraCube
import Mathlib

/-!
# Friedgut: Lemma 2.8, item 1 (low-degree monotone functions and umvirates)

> **Lemma 2.8.1.** Let `0 < p < 1/2`, `t ≥ 1`, and let `f : {0,1}ⁿ → {0,1}` be monotone with
> `f̂(S) = 0` for all `|S| > t`. Then either `f ≡ 0` or `E[f] ≥ p^t`, and if `E[f] = p^t` then
> `f` is a `t`-umvirate.

The formal statement is `umvirate_of_degree_le`, with the uniqueness form
`isUmvirate_of_muP_eq`. The file ends with the facts that a `t`-umvirate is a `t`-intersecting
up-set of measure `p^t` and Fourier degree `≤ t`.

## Proof

The paper argues by double induction on `t` and `n` through the restrictions `f₀, f₁`. We use
instead the Möbius (multilinear-polynomial) coefficient
`mobius g A = ∑_{B ⊆ A} (-1)^{|A \ B|} g(B)`:

* each `μ_p`-character `χ_S(x)` depends only on `x ∩ S`, so its Möbius coefficient at `A`
  vanishes unless `A ⊆ S` (`mobius_chi_eq_zero`); by the Fourier expansion, if `f̂` vanishes above
  level `t` then `mobius f A = 0` for every `|A| > t` (`mobius_eq_zero_of_fhat`);
* if `A` is a *minimal* member of `F`, then `mobius (1_F) A = 1` (`mobius_indicator_minimal`).

Hence every minimal member of `F` has at most `t` elements (`card_le_of_minimal`), and every
member of `F` contains a member of size `≤ t` (`exists_subset_mem_card_le`). For an up-set this
gives `up(A) ⊆ F` with `|A| ≤ t`, so `μ_p(F) ≥ p^{|A|} ≥ p^t`, with equality forcing `|A| = t` and
`F = up(A)`. This only needs `0 < p < 1`; neither `p < 1/2` nor `t ≥ 1` is used.

## Remarks on the paper's argument

The paper's induction is correct up to one typo: from `f₀ ≡ 0` and its fact 2 one gets
`f̂(S) = -√(p/q) f̂(S ∪ {n})`, not `-(p/q) f̂(S ∪ {n})`; the conclusion `f̂₁(S) = 0` for `|S| = t`
is unaffected. The hypothesis `p < 1/2` is used there only for the `t > n` base case
(`E[f] ≥ p^n` for nonzero Boolean `f`), which the argument here does not need.
## References

* Ehud Friedgut, *On the measure of intersecting families, uniqueness and stability*,
  Combinatorica 28 (2008).
-/

open Finset

namespace Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-- The Möbius transform on the cube: the coefficient of `∏_{i ∈ A} x_i` in the multilinear
polynomial representing `g`. -/
def mobius (g : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * g B

/-- If `g` ignores coordinate `i ∈ A`, its Möbius coefficient at `A` vanishes. -/
theorem mobius_eq_zero_of_insert_invariant {g : Finset (Fin n) → ℝ} {A : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ A) (hg : ∀ B, g (insert i B) = g B) : mobius g A = 0 := by
  obtain ⟨A', hiA', rfl⟩ : ∃ A', i ∉ A' ∧ A = insert i A' :=
    ⟨A.erase i, notMem_erase i A, (insert_erase hi).symm⟩
  unfold mobius
  rw [sum_powerset_insert hiA', ← sum_add_distrib]
  refine sum_eq_zero fun B hB => ?_
  have hB' : B ⊆ A' := mem_powerset.mp hB
  have hiB : i ∉ B := fun h => hiA' (hB' h)
  have h1 : insert i A' \ B = insert i (A' \ B) := by
    ext j; simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · subst h; exact ⟨Or.inl rfl, hiB⟩
      · exact ⟨Or.inr h, h'⟩
  have h2 : insert i A' \ insert i B = A' \ B := by
    ext j; simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (Or.inl h) h'
      · exact ⟨h, fun h'' => h' (Or.inr h'')⟩
    · rintro ⟨h, h'⟩
      refine ⟨Or.inr h, ?_⟩
      rintro (h'' | h'')
      · subst h''; exact hiA' h
      · exact h' h''
  have h3 : i ∉ A' \ B := fun h => hiA' (mem_sdiff.mp h).1
  rw [h1, h2, card_insert_of_notMem h3, hg, pow_succ]
  ring

/-- `χ_S` ignores coordinates outside `S`. -/
theorem chi_insert_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (B : Finset (Fin n)) : chi p S (insert i B) = chi p S B := by
  unfold chi
  refine prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [mem_insert, hji]

/-- The Möbius coefficient of `χ_S` at `A` vanishes unless `A ⊆ S`. -/
theorem mobius_chi_eq_zero {S A : Finset (Fin n)} (h : ¬ A ⊆ S) : mobius (chi p S) A = 0 := by
  obtain ⟨i, hiA, hiS⟩ := not_subset.mp h
  exact mobius_eq_zero_of_insert_invariant hiA (chi_insert_of_notMem hiS)

/-- If `f̂` vanishes above level `t`, the multilinear polynomial of `f` has degree `≤ t`. -/
theorem mobius_eq_zero_of_fhat (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : ∀ S : Finset (Fin n), t < S.card → fhat p f S = 0) {A : Finset (Fin n)}
    (hA : t < A.card) : mobius f A = 0 := by
  have hx : ∀ B, f B = ∑ S, fhat p f S * chi p S B := fun B => expansion hp0 hp1 f B
  have hlin : mobius f A = ∑ S, fhat p f S * mobius (chi p S) A := by
    unfold mobius
    rw [sum_congr rfl fun B _ => by rw [hx B]]
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun S _ => sum_congr rfl fun B _ => by ring
  rw [hlin]
  refine sum_eq_zero fun S _ => ?_
  by_cases hS : t < S.card
  · rw [hf S hS, zero_mul]
  · have hAS : ¬ A ⊆ S := fun h => hS (lt_of_lt_of_le hA (card_le_card h))
    rw [mobius_chi_eq_zero hAS, mul_zero]

/-- The Möbius coefficient of an indicator at a minimal member is `1`. -/
theorem mobius_indicator_minimal {F : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hA : A ∈ F) (hmin : ∀ B, B ⊂ A → B ∉ F) : mobius (indicator' F) A = 1 := by
  unfold mobius
  rw [sum_eq_single A]
  · simp [indicator', hA]
  · intro B hB hne
    have : B ⊂ A := ssubset_of_subset_of_ne (mem_powerset.mp hB) hne
    simp [indicator', hmin B this]
  · intro h; exact absurd (mem_powerset_self A) h

/-- If `1_F` has Fourier degree `≤ t` under `μ_p`, every minimal member of `F` has at most `t`
elements. `F` need not be an up-set. -/
theorem card_le_of_minimal (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} {F : Finset (Finset (Fin n))}
    (hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p (indicator' F) S = 0)
    {A : Finset (Fin n)} (hA : A ∈ F) (hmin : ∀ B, B ⊂ A → B ∉ F) : A.card ≤ t := by
  by_contra h
  have h0 := mobius_eq_zero_of_fhat hp0 hp1 _ hdeg (not_le.mp h)
  rw [mobius_indicator_minimal hA hmin] at h0
  exact one_ne_zero h0

/-- If `1_F` has Fourier degree `≤ t`, every member of `F` contains a member of size `≤ t`. -/
theorem exists_subset_mem_card_le (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ}
    {F : Finset (Finset (Fin n))}
    (hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p (indicator' F) S = 0)
    {A : Finset (Fin n)} (hA : A ∈ F) : ∃ B ∈ F, B ⊆ A ∧ B.card ≤ t := by
  have hne : (A.powerset.filter (· ∈ F)).Nonempty := ⟨A, by simp [hA]⟩
  obtain ⟨B, hB, hBmin⟩ := exists_min_image _ card hne
  simp only [mem_filter, mem_powerset] at hB
  refine ⟨B, hB.2, hB.1, card_le_of_minimal hp0 hp1 hdeg hB.2 fun C hC hCF => ?_⟩
  have := hBmin C (by simp [hC.1.trans hB.1, hCF])
  exact absurd (card_lt_card hC) (not_lt.mpr this)

/-- The principal up-set `{x : A ⊆ x}` has measure `p^{|A|}`. -/
theorem muP_up (A : Finset (Fin n)) : muP p (univ.filter fun x => A ⊆ x) = p ^ A.card := by
  unfold muP
  rw [sum_filter]
  simp_rw [pointMass_eq_prod]
  have hx : ∀ x : Finset (Fin n), (if A ⊆ x then ∏ i, (if i ∈ x then p else 1 - p) else 0) =
      ∏ i, (if i ∈ x then p else (if i ∈ A then 0 else 1 - p)) := by
    intro x
    split_ifs with h
    · refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ x
      · simp [hi]
      · have : i ∉ A := fun h' => hi (h h')
        simp [hi, this]
    · obtain ⟨i, hiA, hix⟩ := not_subset.mp h
      symm
      exact prod_eq_zero (mem_univ i) (by simp [hix, hiA])
  simp_rw [hx]
  rw [sum_cube_prod (fun i => if i ∈ A then 0 else 1 - p) (fun _ => p)]
  have : ∀ i, ((if i ∈ A then (0 : ℝ) else 1 - p) + p) = if i ∈ A then p else 1 := by
    intro i; split_ifs <;> ring
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem muP_mono {F G : Finset (Finset (Fin n))} (hp0 : 0 < p) (hp1 : p < 1) (h : F ⊆ G) :
    muP p F ≤ muP p G :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => (pointMass_pos hp0 hp1 x).le

theorem muP_lt_of_ssubset {F G : Finset (Finset (Fin n))} (hp0 : 0 < p) (hp1 : p < 1)
    (h : F ⊂ G) : muP p F < muP p G := by
  obtain ⟨x, hxG, hxF⟩ := exists_of_ssubset h
  exact sum_lt_sum_of_subset h.1 hxG hxF (pointMass_pos hp0 hp1 x)
    fun y _ _ => (pointMass_pos hp0 hp1 y).le

/-- **Lemma 2.8, item 1** (Friedgut 2008). Let `F` be an up-set whose indicator has `μ_p`-Fourier
degree at most `t`. Then either `F = ∅` (`f ≡ 0`), or `μ_p(F) ≥ p^t`, and if `μ_p(F) = p^t` then
`F` is a `t`-umvirate. Holds for every `0 < p < 1` and every `t` (the paper assumes
`p < 1/2`, `t ≥ 1`). -/
theorem umvirate_of_degree_le (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ}
    {F : Finset (Finset (Fin n))} (hF : IsUpset F)
    (hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p (indicator' F) S = 0) :
    F = ∅ ∨ (p ^ t ≤ muP p F ∧ (muP p F = p ^ t → IsUmvirate t F)) := by
  rcases F.eq_empty_or_nonempty with h | ⟨A0, hA0⟩
  · exact Or.inl h
  right
  obtain ⟨A, hAF, -, hAt⟩ := exists_subset_mem_card_le hp0 hp1 hdeg hA0
  have hup : (univ.filter fun x => A ⊆ x) ⊆ F := by
    intro x hx
    exact hF A hAF x (mem_filter.mp hx).2
  have hmu : p ^ A.card ≤ muP p F := muP_up (p := p) A ▸ muP_mono hp0 hp1 hup
  have hpow : p ^ t ≤ p ^ A.card := pow_le_pow_of_le_one hp0.le hp1.le hAt
  refine ⟨hpow.trans hmu, fun heq => ?_⟩
  have hcard : A.card = t := by
    refine le_antisymm hAt (not_lt.mp fun hlt => ?_)
    have := pow_lt_pow_right_of_lt_one₀ hp0 hp1 hlt
    linarith
  refine ⟨A, hcard, ?_⟩
  by_contra hne
  have hlt := muP_lt_of_ssubset hp0 hp1 (ssubset_of_subset_of_ne hup (Ne.symm hne))
  rw [muP_up, hcard] at hlt
  linarith

/-- Uniqueness form: an up-set of Fourier degree `≤ t` and measure exactly `p^t` is a
`t`-umvirate. -/
theorem isUmvirate_of_muP_eq (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ}
    {F : Finset (Finset (Fin n))} (hF : IsUpset F)
    (hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p (indicator' F) S = 0)
    (hmu : muP p F = p ^ t) : IsUmvirate t F := by
  rcases umvirate_of_degree_le hp0 hp1 hF hdeg with h | h
  · subst h
    have : (0 : ℝ) < p ^ t := pow_pos hp0 t
    simp [muP] at hmu
    linarith
  · exact h.2 hmu

/-! ## The extremal examples: `t`-umvirates -/

theorem muP_of_isUmvirate {t : ℕ} {F : Finset (Finset (Fin n))} (hF : IsUmvirate t F) :
    muP p F = p ^ t := by
  obtain ⟨T, hT, rfl⟩ := hF
  rw [muP_up, hT]

theorem isTIntersecting_of_isUmvirate {t : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUmvirate t F) : IsTIntersecting t F := by
  obtain ⟨T, hT, rfl⟩ := hF
  intro A hA B hB
  have hTA := (mem_filter.mp hA).2
  have hTB := (mem_filter.mp hB).2
  rw [← hT]
  exact card_le_card (subset_inter hTA hTB)

theorem isUpset_of_isUmvirate {t : ℕ} {F : Finset (Finset (Fin n))} (hF : IsUmvirate t F) :
    IsUpset F := by
  obtain ⟨T, -, rfl⟩ := hF
  intro A hA B hAB
  simp only [mem_filter, mem_univ, true_and] at hA ⊢
  exact hA.trans hAB

/-- A `t`-umvirate has `μ_p`-Fourier degree `≤ t`. -/
theorem fhat_eq_zero_of_isUmvirate (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ}
    {F : Finset (Finset (Fin n))} (hF : IsUmvirate t F) {S : Finset (Fin n)}
    (hS : t < S.card) : fhat p (indicator' F) S = 0 := by
  obtain ⟨T, hT, rfl⟩ := hF
  set r := Real.sqrt ((1 - p) / p)
  set s := Real.sqrt (p / (1 - p))
  have hx : ∀ x : Finset (Fin n),
      pointMass p x * (indicator' (univ.filter fun x => T ⊆ x) x * chi p S x) =
        ∏ i, (if i ∈ x then p * (if i ∈ S then -r else 1)
          else (if i ∈ T then 0 else 1 - p) * (if i ∈ S then s else 1)) := by
    intro x
    rw [pointMass_eq_prod, chi_eq_prod]
    by_cases h : T ⊆ x
    · have : indicator' (univ.filter fun x => T ⊆ x) x = 1 := by simp [indicator', h]
      rw [this, one_mul, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ x
      · by_cases hiS : i ∈ S <;> simp [hi, hiS, r]
      · have : i ∉ T := fun h' => hi (h h')
        by_cases hiS : i ∈ S <;> simp [hi, hiS, this, s]
    · have : indicator' (univ.filter fun x => T ⊆ x) x = 0 := by simp [indicator', h]
      rw [this, zero_mul, mul_zero]
      obtain ⟨i, hiT, hix⟩ := not_subset.mp h
      symm
      exact prod_eq_zero (mem_univ i) (by simp [hix, hiT])
  rw [fhat_def]
  simp_rw [hx]
  rw [sum_cube_prod]
  have hST : ¬ S ⊆ T := fun h => absurd (card_le_card h) (by omega)
  obtain ⟨i, hiS, hiT⟩ := not_subset.mp hST
  refine prod_eq_zero (mem_univ i) ?_
  simp only [hiS, hiT, ite_true, ite_false]
  have := cross_aux hp0 hp1
  linarith

end

end Boolean.Friedgut
