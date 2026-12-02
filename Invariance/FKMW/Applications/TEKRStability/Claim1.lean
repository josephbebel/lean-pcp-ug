import Invariance.FKMW.Applications.TEKRStability.Basic

/-!
# Cross-intersecting step: a close junta family is `t`-intersecting on its patterns

In the proof of Theorem 9.3 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the
slice*, a `t`-intersecting family `F` is close to a junta family `juntaFam k J P`.  If two patterns
`A, B ∈ P` meet in fewer than `t` points, the links of `A` and `B` in `F` are cross-intersecting
families on `Jᶜ`, so the weak Frankl–Tokushige bound (`cross_intersecting_weak_on`) shows that
the symmetric difference of `F` and the junta family has at least half the size of the pattern
class of `A` (`patClass_le_symmDiff`).  `tekr_core` uses this to show that the patterns of a close
junta family pairwise `t`-intersect.
-/

namespace Invariance.FKMW

section

namespace Applications

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Weak Frankl–Tokushige for families supported in a subset `T` of the ground set. -/
theorem cross_intersecting_weak_on {a b : ℕ} (T : Finset (Fin n)) (hab : a ≤ b)
    (hn : a + b ≤ T.card) (𝒜 ℬ : Finset (Finset (Fin n)))
    (h𝒜 : ∀ X ∈ 𝒜, X ⊆ T ∧ X.card = a) (hℬ : ∀ Y ∈ ℬ, Y ⊆ T ∧ Y.card = b)
    (hcross : ∀ X ∈ 𝒜, ∀ Y ∈ ℬ, (X ∩ Y).Nonempty) :
    𝒜.card + ℬ.card ≤ Nat.choose T.card b := by
  classical
  set m := T.card with hm
  let e : Fin m ↪o Fin n := T.orderEmbOfFin rfl
  have hrange : ∀ x, x ∈ T ↔ ∃ i, e i = x := by
    intro x
    constructor
    · intro hx
      have : x ∈ Set.range (T.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem T rfl i
  let pull : Finset (Fin n) → Finset (Fin m) := fun X => Finset.univ.filter fun i => e i ∈ X
  have hpull : ∀ X, X ⊆ T → (pull X).map e.toEmbedding = X := by
    intro X hX
    ext x
    simp only [Finset.mem_map, pull, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := (hrange x).mp (hX hx)
      exact ⟨i, hx, rfl⟩
  have key : ∀ (c : ℕ) (𝒞 : Finset (Finset (Fin n))), (∀ X ∈ 𝒞, X ⊆ T ∧ X.card = c) →
      ∃ 𝒞' : Finset (Finset (Fin m)), IsUniform c 𝒞' ∧ 𝒞.card ≤ 𝒞'.card ∧
        ∀ X' ∈ 𝒞', X'.map e.toEmbedding ∈ 𝒞 := by
    intro c 𝒞 h𝒞
    have hinj : Set.InjOn pull ↑𝒞 := by
      intro X hX X' hX' hXX'
      rw [← hpull X (h𝒞 X hX).1, ← hpull X' (h𝒞 X' hX').1, hXX']
    refine ⟨𝒞.image pull, ?_, (Finset.card_image_of_injOn hinj).ge, ?_⟩
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      have := congrArg Finset.card (hpull X (h𝒞 X hX).1)
      rw [Finset.card_map] at this
      rw [this]; exact (h𝒞 X hX).2
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [hpull X (h𝒞 X hX).1]; exact hX
  obtain ⟨𝒜', hu𝒜, hc𝒜, hm𝒜⟩ := key a 𝒜 h𝒜
  obtain ⟨ℬ', huℬ, hcℬ, hmℬ⟩ := key b ℬ hℬ
  have hcr : ∀ X' ∈ 𝒜', ∀ Y' ∈ ℬ', (X' ∩ Y').Nonempty := by
    intro X' hX' Y' hY'
    obtain ⟨x, hx⟩ := hcross _ (hm𝒜 X' hX') _ (hmℬ Y' hY')
    rw [← Finset.map_inter] at hx
    obtain ⟨y, hy, -⟩ := Finset.mem_map.mp hx
    exact ⟨y, hy⟩
  have := cross_intersecting_weak' (n := m) hab hn 𝒜' ℬ' hu𝒜 huℬ hcr
  omega

/-- Counting the traces: `|patClass k J A ∩ F|` is the number of `(k - |A|)`-subsets `X` of `Jᶜ`
with `A ∪ X ∈ F` (the link of `A` in `F`). -/
lemma card_patClass_inter {k : ℕ} {F : Finset (Finset (Fin n))} {J A : Finset (Fin n)}
    (hA : A ⊆ J) (hAk : A.card ≤ k) :
    (patClass k J A ∩ F).card =
      (((Jᶜ).powersetCard (k - A.card)).filter fun X => A ∪ X ∈ F).card := by
  classical
  symm
  refine Finset.card_bij (fun X _ => A ∪ X) ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hX
    rw [Finset.mem_inter]
    refine ⟨?_, hX.2⟩
    have hXJ : Disjoint A X := by
      rw [Finset.disjoint_left]
      intro x hxA hxX
      have := hX.1.1 hxX
      simp at this
      exact this (hA hxA)
    simp only [patClass, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hXJ, hX.1.2]; omega
    · have hXJ' : X ∩ J = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have := hX.1.1 (Finset.mem_inter.mp hx).1
        simp at this
        exact this (Finset.mem_inter.mp hx).2
      rw [Finset.union_inter_distrib_right, hXJ', Finset.union_empty]
      exact Finset.inter_eq_left.mpr hA
  · intro X hX X' hX' hXX'
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hX hX'
    have h1 : (A ∪ X) \ J = X := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxJ⟩
        · exact absurd (hA hx) hxJ
        · exact hx
      · intro hx
        refine ⟨Or.inr hx, ?_⟩
        have := hX.1.1 hx
        simpa using this
    have h2 : (A ∪ X') \ J = X' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxJ⟩
        · exact absurd (hA hx) hxJ
        · exact hx
      · intro hx
        refine ⟨Or.inr hx, ?_⟩
        have := hX'.1.1 hx
        simpa using this
    rw [← h1, ← h2, hXX']
  · intro S hS
    rw [Finset.mem_inter] at hS
    simp only [patClass, Finset.mem_filter, Finset.mem_powersetCard] at hS
    refine ⟨S \ J, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun x hx => by simp only [Finset.mem_sdiff] at hx; simpa using hx.2, ?_⟩, ?_⟩
      · have := Finset.card_sdiff_add_card_inter S J
        rw [hS.1.2, hS.1.1.2] at this
        omega
      · have : A ∪ S \ J = S := by
          rw [← hS.1.2, Finset.union_comm, Finset.sdiff_union_inter]
        rw [this]; exact hS.2
    · have : A ∪ S \ J = S := by
        rw [← hS.1.2, Finset.union_comm, Finset.sdiff_union_inter]
      exact this

/-- If `F` is `t`-intersecting, `n ≥ 2k + |J|`, and two patterns `A, B ∈ P` with `|B| ≤ |A| ≤ k`
meet in fewer than `t` points, then `|patClass k J A| ≤ 2 |F △ juntaFam k J P|`. -/
theorem patClass_le_symmDiff {t k : ℕ} {F : Finset (Finset (Fin n))}
    (hFi : IsTIntersecting t F) {J : Finset (Fin n)} {P : Finset (Finset (Fin n))}
    (hn : 2 * k + J.card ≤ n) {A B : Finset (Fin n)} (hA : A ∈ P) (hB : B ∈ P)
    (hAJ : A ⊆ J) (hBJ : B ⊆ J) (hAk : A.card ≤ k) (hBk : B.card ≤ k)
    (hAB : (A ∩ B).card < t) (hBA : B.card ≤ A.card) :
    (patClass k J A).card ≤ 2 * (symmDiff F (juntaFam k J P)).card := by
  classical
  set T : Finset (Fin n) := Jᶜ with hT
  have hTc : T.card = n - J.card := by rw [hT, Finset.card_compl, Fintype.card_fin]
  set a := k - A.card with ha
  set b := k - B.card with hb
  let 𝒜 : Finset (Finset (Fin n)) := (T.powersetCard a).filter fun X => A ∪ X ∈ F
  let ℬ : Finset (Finset (Fin n)) := (T.powersetCard b).filter fun X => B ∪ X ∈ F
  have hcross : ∀ X ∈ 𝒜, ∀ Y ∈ ℬ, (X ∩ Y).Nonempty := by
    intro X hX Y hY
    simp only [𝒜, ℬ, Finset.mem_filter, Finset.mem_powersetCard] at hX hY
    have h1 := hFi _ hX.2 _ hY.2
    have hXT : ∀ x ∈ X, x ∉ J := fun x hx => by simpa [hT] using hX.1.1 hx
    have hYT : ∀ x ∈ Y, x ∉ J := fun x hx => by simpa [hT] using hY.1.1 hx
    have heq : (A ∪ X) ∩ (B ∪ Y) = (A ∩ B) ∪ (X ∩ Y) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx1, hx2 | hx2⟩
        · exact Or.inl ⟨hx1, hx2⟩
        · exact absurd (hAJ hx1) (hYT x hx2)
        · exact absurd (hBJ hx2) (hXT x hx1)
        · exact Or.inr ⟨hx1, hx2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, Or.inl h2⟩
        · exact ⟨Or.inr h1, Or.inr h2⟩
    have hdisj : Disjoint (A ∩ B) (X ∩ Y) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hXT x (Finset.mem_inter.mp hx2).1 (hAJ (Finset.mem_inter.mp hx1).1)
    rw [heq, Finset.card_union_of_disjoint hdisj] at h1
    rw [← Finset.card_pos]
    omega
  have hsum : 𝒜.card + ℬ.card ≤ Nat.choose (n - J.card) b := by
    have := cross_intersecting_weak_on T (a := a) (b := b) (by omega) (by omega) 𝒜 ℬ
      (fun X hX => by simp only [𝒜, Finset.mem_filter, Finset.mem_powersetCard] at hX; exact hX.1)
      (fun X hX => by simp only [ℬ, Finset.mem_filter, Finset.mem_powersetCard] at hX; exact hX.1)
      hcross
    rwa [hTc] at this
  have hcA : (patClass k J A).card = Nat.choose (n - J.card) a := card_patClass hAJ hAk
  have hcB : (patClass k J B).card = Nat.choose (n - J.card) b := card_patClass hBJ hBk
  have hqA : (patClass k J A ∩ F).card = 𝒜.card := card_patClass_inter hAJ hAk
  have hqB : (patClass k J B ∩ F).card = ℬ.card := card_patClass_inter hBJ hBk
  have hsubA : patClass k J A \ F ⊆ symmDiff F (juntaFam k J P) := by
    intro S hS
    rw [Finset.mem_sdiff] at hS
    rw [Finset.mem_symmDiff]
    exact Or.inr ⟨patClass_subset_juntaFam hA hS.1, hS.2⟩
  have hsubB : patClass k J B \ F ⊆ symmDiff F (juntaFam k J P) := by
    intro S hS
    rw [Finset.mem_sdiff] at hS
    rw [Finset.mem_symmDiff]
    exact Or.inr ⟨patClass_subset_juntaFam hB hS.1, hS.2⟩
  have hdA := Finset.card_sdiff_add_card_inter (patClass k J A) F
  have hdB := Finset.card_sdiff_add_card_inter (patClass k J B) F
  by_cases hAeq : A = B
  · subst hAeq
    have hab : a = b := rfl
    have h𝒜ℬ : 𝒜.card = ℬ.card := rfl
    have := Finset.card_le_card hsubA
    omega
  · have hdisj : Disjoint (patClass k J A \ F) (patClass k J B \ F) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset (disjoint_patClass hAeq))
    have hunion : (patClass k J A \ F) ∪ (patClass k J B \ F) ⊆ symmDiff F (juntaFam k J P) :=
      Finset.union_subset hsubA hsubB
    have h1 := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj] at h1
    omega

end

end Applications

end

end Invariance.FKMW
