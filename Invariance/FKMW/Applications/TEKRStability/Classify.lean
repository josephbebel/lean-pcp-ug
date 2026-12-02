import Invariance.FKMW.Applications.TEKRStability.Basic

/-!
# Classification of `t`-intersecting pattern families

For `t ≥ 2`, a `t`-intersecting family `𝒢` of subsets of a set of at most `M` points is a
`t`-star, a `(t,1)`-Frankl family, or has `μ_p(𝒢) ≤ p^t - γ` for all `p ∈ [plo, 1/(t+1)]`, with
`γ > 0` depending only on `t`, `plo` and `M` (`tekr_classify`, for pattern families on a
coordinate set `J ⊆ [n]`).  For a single family the gap comes from the `μ_p` form of the
`t`-intersecting EKR theorem with its uniqueness statement (`tEKR_mup`) and compactness of the
`p`-interval (`gap_single`); there are finitely many families on at most `M` points (`tekr_gap`).
This is the finite step of the proof of Theorem 9.3 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice*.
-/

namespace Invariance.FKMW

section

namespace Applications

open scoped BigOperators

noncomputable section

lemma exists_pos_forall {ι : Type*} (s : Finset ι) (Q : ι → ℝ → Prop)
    (hmono : ∀ i γ γ', 0 < γ' → γ' ≤ γ → Q i γ → Q i γ')
    (h : ∀ i ∈ s, ∃ γ, 0 < γ ∧ Q i γ) : ∃ γ, 0 < γ ∧ ∀ i ∈ s, Q i γ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s has ih =>
    obtain ⟨γ1, h1, hQ1⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨γ2, h2, hQ2⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min γ1 γ2, lt_min h1 h2, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_right _ _) hQ2
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_left _ _) (hQ1 i hi)

/-- A single `t`-intersecting family `𝒢` on `Fin j` that is neither a `t`-star nor a
`(t,1)`-Frankl family has `μ_p(𝒢) ≤ p^t - γ` for some `γ > 0` and all `p ∈ [plo, 1/(t+1)]`. -/
lemma gap_single (t : ℕ) (ht : 2 ≤ t) (plo : ℝ) (hplo : 0 < plo) (j : ℕ)
    (𝒢 : Finset (Finset (Fin j))) (hI : IsTIntersecting t 𝒢)
    (hs : ¬ ∃ S : Finset (Fin j), S.card = t ∧ 𝒢 = Finset.univ.powerset.filter fun A => S ⊆ A)
    (hf : ¬ ∃ S : Finset (Fin j), S.card = t + 2 ∧
      𝒢 = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ p : ℝ, plo ≤ p → p ≤ 1 / ((t : ℝ) + 1) → muP j p 𝒢 ≤ p ^ t - γ := by
  by_cases hne : plo ≤ 1 / ((t : ℝ) + 1)
  · have hcont : Continuous fun p : ℝ => p ^ t - muP j p 𝒢 := by
      unfold muP; fun_prop
    obtain ⟨p0, hp0, hmin⟩ := (isCompact_Icc (a := plo) (b := 1 / ((t : ℝ) + 1))).exists_isMinOn
      ⟨plo, le_refl _, hne⟩ hcont.continuousOn
    have hp0pos : 0 < p0 := lt_of_lt_of_le hplo hp0.1
    obtain ⟨hle, hstar, hfr⟩ := tEKR_mup (J := j) (t := t) (by omega) hp0pos hp0.2 𝒢 hI
    have hlt : muP j p0 𝒢 < p0 ^ t := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      rcases lt_or_eq_of_le hp0.2 with hlt | heq'
      · exact hs (hstar hlt heq)
      · rcases hfr ht heq' heq with h | h
        · exact hs h
        · exact hf h
    refine ⟨p0 ^ t - muP j p0 𝒢, by linarith, fun p hp1 hp2 => ?_⟩
    have := hmin (show p ∈ Set.Icc plo (1 / ((t : ℝ) + 1)) from ⟨hp1, hp2⟩)
    simp only [Set.mem_ofPred_eq] at this
    linarith
  · refine ⟨1, one_pos, fun p hp1 hp2 => ?_⟩
    exact absurd (hp1.trans hp2) hne

/-- The gap of `gap_single`, uniform over all families on `Fin j` with `j ≤ M`. -/
theorem tekr_gap (t : ℕ) (ht : 2 ≤ t) (plo : ℝ) (hplo : 0 < plo) (M : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ j ≤ M, ∀ 𝒢 : Finset (Finset (Fin j)), IsTIntersecting t 𝒢 →
      (¬ ∃ S : Finset (Fin j), S.card = t ∧ 𝒢 = Finset.univ.powerset.filter fun A => S ⊆ A) →
      (¬ ∃ S : Finset (Fin j), S.card = t + 2 ∧
          𝒢 = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card) →
      ∀ p : ℝ, plo ≤ p → p ≤ 1 / ((t : ℝ) + 1) → muP j p 𝒢 ≤ p ^ t - γ := by
  classical
  have hj : ∀ j : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ 𝒢 : Finset (Finset (Fin j)), IsTIntersecting t 𝒢 →
      (¬ ∃ S : Finset (Fin j), S.card = t ∧ 𝒢 = Finset.univ.powerset.filter fun A => S ⊆ A) →
      (¬ ∃ S : Finset (Fin j), S.card = t + 2 ∧
          𝒢 = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card) →
      ∀ p : ℝ, plo ≤ p → p ≤ 1 / ((t : ℝ) + 1) → muP j p 𝒢 ≤ p ^ t - γ := by
    intro j
    obtain ⟨γ, hγ, h⟩ := exists_pos_forall (Finset.univ : Finset (Finset (Finset (Fin j))))
      (fun 𝒢 γ => IsTIntersecting t 𝒢 →
        (¬ ∃ S : Finset (Fin j), S.card = t ∧ 𝒢 = Finset.univ.powerset.filter fun A => S ⊆ A) →
        (¬ ∃ S : Finset (Fin j), S.card = t + 2 ∧
          𝒢 = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card) →
        ∀ p : ℝ, plo ≤ p → p ≤ 1 / ((t : ℝ) + 1) → muP j p 𝒢 ≤ p ^ t - γ)
      (fun 𝒢 γ γ' hγ' hle hQ h1 h2 h3 p hp1 hp2 => by
        have := hQ h1 h2 h3 p hp1 hp2
        linarith)
      (fun 𝒢 _ => by
        by_cases h1 : IsTIntersecting t 𝒢
        · by_cases h2 : ∃ S : Finset (Fin j), S.card = t ∧
              𝒢 = Finset.univ.powerset.filter fun A => S ⊆ A
          · exact ⟨1, one_pos, fun _ h _ _ _ => absurd h2 h⟩
          · by_cases h3 : ∃ S : Finset (Fin j), S.card = t + 2 ∧
                𝒢 = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card
            · exact ⟨1, one_pos, fun _ _ h _ _ => absurd h3 h⟩
            · obtain ⟨γ, hγ, h⟩ := gap_single t ht plo hplo j 𝒢 h1 h2 h3
              exact ⟨γ, hγ, fun _ _ _ p hp1 hp2 => h p hp1 hp2⟩
        · exact ⟨1, one_pos, fun h => absurd h h1⟩)
    exact ⟨γ, hγ, fun 𝒢 h1 h2 h3 p hp1 hp2 => h 𝒢 (Finset.mem_univ _) h1 h2 h3 p hp1 hp2⟩
  obtain ⟨γ, hγ, h⟩ := exists_pos_forall (Finset.range (M + 1))
    (fun j γ => ∀ 𝒢 : Finset (Finset (Fin j)), IsTIntersecting t 𝒢 →
      (¬ ∃ S : Finset (Fin j), S.card = t ∧ 𝒢 = Finset.univ.powerset.filter fun A => S ⊆ A) →
      (¬ ∃ S : Finset (Fin j), S.card = t + 2 ∧
          𝒢 = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card) →
      ∀ p : ℝ, plo ≤ p → p ≤ 1 / ((t : ℝ) + 1) → muP j p 𝒢 ≤ p ^ t - γ)
    (fun j γ γ' hγ' hle hQ 𝒢 h1 h2 h3 p hp1 hp2 => by
      have := hQ 𝒢 h1 h2 h3 p hp1 hp2
      linarith)
    (fun j _ => hj j)
  exact ⟨γ, hγ, fun j hjM => h j (Finset.mem_range.mpr (by omega))⟩

section Relabel

variable (J : Finset (Fin n))

/-- The order embedding `Fin |J| ↪ Fin n` with range `J`. -/
def relabel : Fin J.card ↪ Fin n := (J.orderEmbOfFin rfl).toEmbedding

lemma mem_iff_relabel (x : Fin n) : x ∈ J ↔ ∃ i, relabel J i = x := by
  constructor
  · intro hx
    have : x ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem J rfl i

/-- Pull a subset of `J` back to `Fin |J|`. -/
def pullBack (B : Finset (Fin n)) : Finset (Fin J.card) :=
  Finset.univ.filter fun i => relabel J i ∈ B

lemma map_pullBack {B : Finset (Fin n)} (hB : B ⊆ J) : (pullBack J B).map (relabel J) = B := by
  ext x
  simp only [Finset.mem_map, pullBack, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx
    obtain ⟨i, rfl⟩ := (mem_iff_relabel J x).mp (hB hx)
    exact ⟨i, hx, rfl⟩

/-- The family `P` of subsets of `J`, relabelled as a family on `Fin |J|`. -/
def pullFam (P : Finset (Finset (Fin n))) : Finset (Finset (Fin J.card)) :=
  Finset.univ.powerset.filter fun B' => B'.map (relabel J) ∈ P

lemma mem_pullFam {P : Finset (Finset (Fin n))} {B' : Finset (Fin J.card)} :
    B' ∈ pullFam J P ↔ B'.map (relabel J) ∈ P := by
  simp [pullFam]

lemma map_subset_J (B' : Finset (Fin J.card)) : B'.map (relabel J) ⊆ J := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
  exact (mem_iff_relabel J _).mpr ⟨i, rfl⟩

lemma muJ_eq {P : Finset (Finset (Fin n))} (hP : ∀ B ∈ P, B ⊆ J) (p : ℝ) :
    muJ p J P = muP J.card p (pullFam J P) := by
  unfold muJ muP
  symm
  refine Finset.sum_nbij (fun B' => B'.map (relabel J)) ?_ ?_ ?_ ?_
  · intro B' hB'; exact (mem_pullFam J).mp hB'
  · intro B1 _ B2 _ h
    exact Finset.map_injective (relabel J) h
  · intro B hB
    have hB' : B ∈ P := hB
    refine ⟨pullBack J B, ?_, map_pullBack J (hP B hB')⟩
    show pullBack J B ∈ pullFam J P
    rw [mem_pullFam, map_pullBack J (hP B hB')]; exact hB'
  · intro B' _
    rw [Finset.card_map]

lemma isTIntersecting_pullFam {t : ℕ} {P : Finset (Finset (Fin n))} (hP : IsTIntersecting t P) :
    IsTIntersecting t (pullFam J P) := by
  intro B1 h1 B2 h2
  have := hP _ ((mem_pullFam J).mp h1) _ ((mem_pullFam J).mp h2)
  rwa [← Finset.map_inter, Finset.card_map] at this

end Relabel

/-- `tekr_gap` for pattern families on a coordinate set `J ⊆ [n]` with `|J| ≤ M`: a
`t`-intersecting `P` satisfies `muJ p J P ≤ p^t - γ` for all `p ∈ [plo, 1/(t+1)]`, or is the
`t`-star of some `U ⊆ J` with `|U| = t`, or is the `(t,1)`-Frankl family of some `U ⊆ J` with
`|U| = t + 2`. -/
theorem tekr_classify (t : ℕ) (ht : 2 ≤ t) (plo : ℝ) (hplo : 0 < plo) (M : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {n : ℕ} (J : Finset (Fin n)), J.card ≤ M →
      ∀ P : Finset (Finset (Fin n)), (∀ B ∈ P, B ⊆ J) → IsTIntersecting t P →
      ∀ p : ℝ, plo ≤ p → p ≤ 1 / ((t : ℝ) + 1) →
        muJ p J P ≤ p ^ t - γ ∨
        (∃ U : Finset (Fin n), U ⊆ J ∧ U.card = t ∧ P = J.powerset.filter fun A => U ⊆ A) ∨
        (∃ U : Finset (Fin n), U ⊆ J ∧ U.card = t + 2 ∧
          P = J.powerset.filter fun A => t + 1 ≤ (A ∩ U).card) := by
  classical
  obtain ⟨γ, hγ, hgap⟩ := tekr_gap t ht plo hplo M
  refine ⟨γ, hγ, ?_⟩
  intro n J hJ P hP hI p hp1 hp2
  by_cases hs : ∃ S : Finset (Fin J.card), S.card = t ∧
      pullFam J P = Finset.univ.powerset.filter fun A => S ⊆ A
  · right; left
    obtain ⟨S, hS, hSP⟩ := hs
    refine ⟨S.map (relabel J), map_subset_J J S, by rw [Finset.card_map, hS], ?_⟩
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hB
      have hBJ := hP B hB
      refine ⟨hBJ, ?_⟩
      have h1 : pullBack J B ∈ pullFam J P := by
        rw [mem_pullFam, map_pullBack J hBJ]; exact hB
      rw [hSP] at h1
      have h2 := (Finset.mem_filter.mp h1).2
      rw [← map_pullBack J hBJ]
      exact Finset.map_subset_map.mpr h2
    · rintro ⟨hBJ, hSB⟩
      have h1 : pullBack J B ∈ pullFam J P := by
        rw [hSP, Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        intro i hi
        have : relabel J i ∈ S.map (relabel J) := Finset.mem_map_of_mem _ hi
        simpa [pullBack] using hSB this
      have := (mem_pullFam J).mp h1
      rwa [map_pullBack J hBJ] at this
  · by_cases hf : ∃ S : Finset (Fin J.card), S.card = t + 2 ∧
        pullFam J P = Finset.univ.powerset.filter fun A => t + 1 ≤ (A ∩ S).card
    · right; right
      obtain ⟨S, hS, hSP⟩ := hf
      refine ⟨S.map (relabel J), map_subset_J J S, by rw [Finset.card_map, hS], ?_⟩
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset]
      have hcard : ∀ B : Finset (Fin n), B ⊆ J →
          ((pullBack J B) ∩ S).card = (B ∩ S.map (relabel J)).card := by
        intro B hB
        rw [← Finset.card_map (relabel J), Finset.map_inter, map_pullBack J hB]
      constructor
      · intro hB
        have hBJ := hP B hB
        refine ⟨hBJ, ?_⟩
        have h1 : pullBack J B ∈ pullFam J P := by
          rw [mem_pullFam, map_pullBack J hBJ]; exact hB
        rw [hSP] at h1
        have h2 := (Finset.mem_filter.mp h1).2
        rwa [hcard B hBJ] at h2
      · rintro ⟨hBJ, hcB⟩
        have h1 : pullBack J B ∈ pullFam J P := by
          rw [hSP, Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          rwa [hcard B hBJ]
        have := (mem_pullFam J).mp h1
        rwa [map_pullBack J hBJ] at this
    · left
      have := hgap J.card hJ (pullFam J P) (isTIntersecting_pullFam J hI) hs hf p hp1 hp2
      rwa [← muJ_eq J hP] at this

lemma juntaFam_star {k : ℕ} {J U : Finset (Fin n)} (hU : U ⊆ J) :
    juntaFam k J (J.powerset.filter fun A => U ⊆ A) = tStar k U := by
  ext S
  simp only [juntaFam, tStar, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, fun x hx => (Finset.mem_inter.mp (h2 hx)).1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Finset.inter_subset_right, fun x hx => Finset.mem_inter.mpr ⟨h2 hx, hU hx⟩⟩

lemma juntaFam_frankl {t k : ℕ} {J U : Finset (Fin n)} (hU : U ⊆ J) :
    juntaFam k J (J.powerset.filter fun A => t + 1 ≤ (A ∩ U).card) = franklFamily t k U := by
  ext S
  simp only [juntaFam, franklFamily, Finset.mem_filter, Finset.mem_powerset]
  have : (S ∩ J) ∩ U = S ∩ U := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hU h3⟩, h3⟩
  rw [this]
  constructor
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Finset.inter_subset_right, h2⟩

end

end Applications

end

end Invariance.FKMW
