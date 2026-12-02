import Invariance.FKMW.Applications.Intersecting.Combinatorics

/-!
# Junta families on the slice: pattern classes, counting, densities, permutations

For `J ⊆ [n]` and a set `P` of patterns `A ⊆ J`, the junta family `juntaFam k J P` is
`{S ∈ ([n] choose k) : S ∩ J ∈ P}`, the disjoint union of the pattern classes
`patClass k J A = {S : S ∩ J = A}` for `A ∈ P`.  This file counts pattern classes, compares the
density of a junta family with its `μ_p` measure `muJ p J P` when `|J|² ≤ p(1-p)n`
(via `measures_close`), and builds permutations fixing `J` that move one set of a pattern class to
another.  These are used in the proof of Theorem 9.3 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice*.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The `k`-sets meeting `J` exactly in `A`. -/
def patClass (k : ℕ) (J A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter fun S => S ∩ J = A

/-- The `k`-sets whose trace on `J` lies in `P`. -/
def juntaFam (k : ℕ) (J : Finset (Fin n)) (P : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter fun S => S ∩ J ∈ P

/-- The `μ_p` measure, on the coordinates `J`, of the set of patterns `P`:
`∑_{B ∈ P} p^{|B|} (1-p)^{|J| - |B|}`. -/
def muJ (p : ℝ) (J : Finset (Fin n)) (P : Finset (Finset (Fin n))) : ℝ :=
  ∑ B ∈ P, p ^ B.card * (1 - p) ^ (J.card - B.card)

lemma card_patClass {k : ℕ} {J A : Finset (Fin n)} (hA : A ⊆ J) (hk : A.card ≤ k) :
    (patClass k J A).card = (n - J.card).choose (k - A.card) := by
  classical
  have h1 : (Jᶜ.powersetCard (k - A.card)).card = (n - J.card).choose (k - A.card) := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  rw [← h1]
  refine Finset.card_bij (fun S _ => S \ J) ?_ ?_ ?_
  · intro S hS
    simp only [patClass, Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => by simp only [Finset.mem_sdiff] at hx; simpa using hx.2, ?_⟩
    have := Finset.card_sdiff_add_card_inter S J
    rw [hS.2, hS.1.2] at this
    omega
  · intro S hS S' hS' hSS'
    simp only [patClass, Finset.mem_filter, Finset.mem_powersetCard] at hS hS'
    have e1 := Finset.sdiff_union_inter S J
    have e2 := Finset.sdiff_union_inter S' J
    rw [← e1, ← e2, hSS', hS.2, hS'.2]
  · intro X hX
    rw [Finset.mem_powersetCard] at hX
    have hXJ : Disjoint A X := by
      rw [Finset.disjoint_left]
      intro x hxA hxX
      have := hX.1 hxX
      simp at this
      exact this (hA hxA)
    have hXJ' : X ∩ J = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hX.1 (Finset.mem_inter.mp hx).1
      simp at this
      exact this (Finset.mem_inter.mp hx).2
    refine ⟨A ∪ X, ?_, ?_⟩
    · simp only [patClass, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hXJ, hX.2]; omega
      · rw [Finset.union_inter_distrib_right, hXJ', Finset.union_empty]
        exact Finset.inter_eq_left.mpr hA
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxJ⟩
        · exact absurd (hA hx) hxJ
        · exact hx
      · intro hx
        refine ⟨Or.inr hx, ?_⟩
        have := hX.1 hx
        simpa using this

lemma patClass_subset_juntaFam {k : ℕ} {J A : Finset (Fin n)} {P : Finset (Finset (Fin n))}
    (hA : A ∈ P) : patClass k J A ⊆ juntaFam k J P := by
  intro S hS
  simp only [patClass, juntaFam, Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2 ▸ hA⟩

lemma disjoint_patClass {k : ℕ} {J A B : Finset (Fin n)} (h : A ≠ B) :
    Disjoint (patClass k J A) (patClass k J B) := by
  rw [Finset.disjoint_left]
  intro S hA hB
  simp only [patClass, Finset.mem_filter] at hA hB
  exact h (hA.2.symm.trans hB.2)

lemma juntaFam_uniform (k : ℕ) (J : Finset (Fin n)) (P : Finset (Finset (Fin n))) :
    IsUniform k (juntaFam k J P) := by
  intro A hA
  simp only [juntaFam, Finset.mem_filter, Finset.mem_powersetCard] at hA
  exact hA.1.2

lemma patClass_eq_juntaFam (k : ℕ) (J A : Finset (Fin n)) :
    patClass k J A = juntaFam k J {A} := by
  ext S
  simp [patClass, juntaFam]

lemma avg_trace_indicator {k : ℕ} (J : Finset (Fin n)) (P : Finset (Finset (Fin n))) :
    avg (fun S : Slice n k => if S.1 ∩ J ∈ P then (1 : ℝ) else 0) =
      ((juntaFam k J P).card : ℝ) / (Nat.choose n k : ℝ) := by
  rw [← avg_famIndicator _ (juntaFam_uniform k J P)]
  congr 1
  funext S
  unfold famIndicator
  by_cases h : S.1 ∩ J ∈ P
  · have : S.1 ∈ juntaFam k J P := by
      simp only [juntaFam, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, S.2⟩, h⟩
    rw [if_pos h, if_pos this]
  · have : S.1 ∉ juntaFam k J P := by
      simp only [juntaFam, Finset.mem_filter, Finset.mem_powersetCard]
      exact fun hh => h hh.2
    rw [if_neg h, if_neg this]

/-- Lower density bound for a pattern class: if `p = k/n` and `|J|² ≤ p(1-p)n`, the class of `A`
has density at least `(1/2) p^{|A|} (1-p)^{|J|-|A|}`. -/
lemma density_patClass_ge {k : ℕ} (hn : 0 < n) {p : ℝ} (hp : p = (k : ℝ) / n)
    (hp0 : 0 < p) (hp1 : p < 1) {J A : Finset (Fin n)} (hA : A ⊆ J)
    (hsmall : (J.card : ℝ) ^ 2 ≤ p * (1 - p) * n) (hJ : J.card ^ 2 ≤ n) :
    (1 / 2) * (p ^ A.card * (1 - p) ^ (J.card - A.card)) ≤
      ((patClass k J A).card : ℝ) / (Nat.choose n k : ℝ) := by
  have hmc := measures_close (r := k) hn hp hp0 hp1 (coords := J) hJ {A}
    (by intro B hB; rw [Finset.mem_singleton] at hB; exact hB ▸ hA)
  rw [avg_trace_indicator, ← patClass_eq_juntaFam] at hmc
  simp only [Finset.sum_singleton] at hmc
  have hpos : 0 < p * (1 - p) * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < 1 - p := by linarith
    positivity
  have hratio : (J.card : ℝ) ^ 2 / (2 * p * (1 - p) * n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by nlinarith [hpos])]
    nlinarith [hsmall]
  have hμ : 0 ≤ p ^ A.card * (1 - p) ^ (J.card - A.card) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have := (abs_le.mp hmc).1
  nlinarith [mul_le_mul_of_nonneg_right hratio hμ]

/-- Upper density bound for a junta family: for `p = k/n` and `|J|² ≤ n`, its density is at most
`muJ p J P · (1 + |J|²/(2p(1-p)n))`. -/
lemma density_juntaFam_le {k : ℕ} (hn : 0 < n) {p : ℝ} (hp : p = (k : ℝ) / n)
    (hp0 : 0 < p) (hp1 : p < 1) {J : Finset (Fin n)} (hJ : J.card ^ 2 ≤ n)
    {P : Finset (Finset (Fin n))} (hP : ∀ B ∈ P, B ⊆ J) :
    ((juntaFam k J P).card : ℝ) / (Nat.choose n k : ℝ) ≤
      muJ p J P * (1 + (J.card : ℝ) ^ 2 / (2 * p * (1 - p) * n)) := by
  have hmc := measures_close (r := k) hn hp hp0 hp1 (coords := J) hJ P hP
  rw [avg_trace_indicator] at hmc
  have := (abs_le.mp hmc).2
  unfold muJ
  nlinarith [this]

/-- A permutation fixing `J` pointwise carrying `S` to `T`, when `S ∩ J = T ∩ J`. -/
lemma exists_perm_of_inter_eq {J S T : Finset (Fin n)} (hcard : S.card = T.card)
    (h : S ∩ J = T ∩ J) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i ∈ J, σ i = i) ∧ S.image σ = T := by
  classical
  have hc : (S \ J).card = (T \ J).card := by
    have h1 := Finset.card_sdiff_add_card_inter S J
    have h2 := Finset.card_sdiff_add_card_inter T J
    rw [h] at h1
    omega
  let φ : ↥(S \ J) ≃ ↥(T \ J) := Finset.equivOfCardEq hc
  let f : Fin n → Fin n := fun x =>
    if hJ : x ∈ J then x else if hS : x ∈ S then (φ ⟨x, Finset.mem_sdiff.2 ⟨hS, hJ⟩⟩ : Fin n) else x
  have hfJ : ∀ x ∈ J, f x = x := fun x hx => by simp [f, hx]
  have hfS : ∀ (x : Fin n) (hS : x ∈ S) (hJ : x ∉ J),
      f x = (φ ⟨x, Finset.mem_sdiff.2 ⟨hS, hJ⟩⟩ : Fin n) := fun x hS hJ => by simp [f, hS, hJ]
  have hinj : Set.InjOn f ↑(J ∪ S) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_union.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_union.mp (Finset.mem_coe.mp hy)
    by_cases hxJ : x ∈ J <;> by_cases hyJ : y ∈ J
    · rwa [hfJ x hxJ, hfJ y hyJ] at hxy
    · have hyS : y ∈ S := hy'.resolve_left hyJ
      have hmem := (φ ⟨y, Finset.mem_sdiff.2 ⟨hyS, hyJ⟩⟩).2
      rw [hfJ x hxJ, hfS y hyS hyJ] at hxy
      exact absurd (hxy ▸ hxJ) (Finset.mem_sdiff.mp hmem).2
    · have hxS : x ∈ S := hx'.resolve_left hxJ
      have hmem := (φ ⟨x, Finset.mem_sdiff.2 ⟨hxS, hxJ⟩⟩).2
      rw [hfJ y hyJ, hfS x hxS hxJ] at hxy
      exact absurd (hxy ▸ hyJ) (Finset.mem_sdiff.mp hmem).2
    · have hxS : x ∈ S := hx'.resolve_left hxJ
      have hyS : y ∈ S := hy'.resolve_left hyJ
      rw [hfS x hxS hxJ, hfS y hyS hyJ] at hxy
      have := φ.injective (Subtype.ext hxy)
      simpa using congrArg Subtype.val this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n) (t := Finset.univ)
    (by simp) (Finset.subset_univ _) hinj
  let σ : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hσ : ∀ x ∈ J ∪ S, σ x = f x := fun x hx => hg x hx
  refine ⟨σ, fun i hi => ?_, ?_⟩
  · rw [hσ i (Finset.mem_union_left _ hi), hfJ i hi]
  · have hsub : S.image σ ⊆ T := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      by_cases hxJ : x ∈ J
      · rw [hσ x (Finset.mem_union_left _ hxJ), hfJ x hxJ]
        have : x ∈ S ∩ J := Finset.mem_inter.2 ⟨hx, hxJ⟩
        rw [h] at this
        exact (Finset.mem_inter.mp this).1
      · rw [hσ x (Finset.mem_union_right _ hx), hfS x hx hxJ]
        exact (Finset.mem_sdiff.mp (φ ⟨x, Finset.mem_sdiff.2 ⟨hx, hxJ⟩⟩).2).1
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ σ.injective, hcard]

end

end Applications

end

end Invariance.FKMW
