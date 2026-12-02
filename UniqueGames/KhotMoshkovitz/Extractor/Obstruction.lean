import Mathlib

/-!
# Lemma 8.1: the finite neighbourhood-count obstruction

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, Section 8.1, Definition 11 and
Lemma 8.1.  As printed, Lemma 8.1 fails at the parameters of the construction; see
`UniqueGames/KhotMoshkovitz/ERRATA.md` E238.

This file proves the deterministic counting core of that obstruction, for an arbitrary finite
bipartite graph given by neighbourhoods `Γ : A → Finset B`:

* if the average left degree is at most `D / 4` and at most a quarter of the left vertices have
  degree zero, then some nonempty neighbourhood `H` with `|H| ≤ D` is the exact neighbourhood of at
  least a `1 / (2 * (|B| + 1) ^ D)` fraction of `A` (`exists_big_fibre`);
* the uniform source on that fibre (`fibreSource`) is supported on positive-degree vertices
  (`fibreSource_ne_zero`), has maximum atom `1 / |fibre|`, hence at most
  `2 * (|B| + 1) ^ D / |A|` (`fibreSource_le`), and its uniform-neighbour law is uniform on `H`
  (`neighborLaw_fibreSource`), at `L¹` distance `2 * (1 - |H| / |B|)` from uniform on `B`
  (`l1Dist_neighborLaw_fibreSource`);
* consequently the graph is not a `(δ, ε)`-extractor (`not_isExtractor`) as soon as
  `δ * 2 * (|B| + 1) ^ D ≤ 1` and `ε < 2 * (1 - D / |B|)`.

`IsExtractor` quantifies only over sources supported on positive-degree vertices, so the value of
the sampler at degree-zero vertices plays no role.

The degree hypotheses for the Section 7 random constraint graph are studied at finite parameters
in `UniqueGames.KhotMoshkovitz.Extractor.Probabilistic`.  The asymptotic parameter substitution
(step 3 of `UniqueGames/KhotMoshkovitz/ERRATA.md` E238) is not formalized.
-/

namespace UniqueGames.KhotMoshkovitz

namespace ExtractorObstruction

open Finset

set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-! ### Definitions -/

/-- The law of the output of the extractor graph: sample `a ∼ P`, then a uniform neighbour of `a`.
A vertex of degree zero contributes no mass (irrelevant for sources supported on positive
degree). -/
noncomputable def neighborLaw (Γ : A → Finset B) (P : A → ℝ) (b : B) : ℝ :=
  ∑ a, P a * (if b ∈ Γ a then 1 / ((Γ a).card : ℝ) else 0)

/-- `L¹` distance of a function on `B` from the uniform law on `B`.  The total-variation distance is
half of this. -/
noncomputable def l1Dist (Q : B → ℝ) : ℝ :=
  ∑ b, |Q b - 1 / (Fintype.card B : ℝ)|

/-- Definition 11 of the paper, for the neighbourhood graph `Γ`: every probability law `P` on `A`
with maximum atom at most `1 / (δ * |A|)` (min-entropy at least `log (δ * |A|)`), supported on
positive-degree vertices, has `L¹`-distance at most `ε` between its uniform-neighbour law and the
uniform law on `B`.  Restricting to positive-degree support only weakens the definition. -/
def IsExtractor (Γ : A → Finset B) (δ ε : ℝ) : Prop :=
  ∀ P : A → ℝ, (∀ a, 0 ≤ P a) → ∑ a, P a = 1 →
    (∀ a, P a ≤ 1 / (δ * (Fintype.card A : ℝ))) →
    (∀ a, P a ≠ 0 → (Γ a).Nonempty) →
    l1Dist (neighborLaw Γ P) ≤ ε

/-! ### Counting neighbourhoods -/

/-- There are at most `(|B| + 1) ^ D` subsets of `B` of size at most `D`. -/
theorem card_small_subsets_le (D : ℕ) :
    (univ.filter fun H : Finset B => H.card ≤ D).card ≤ (Fintype.card B + 1) ^ D := by
  classical
  have key : (univ.filter fun H : Finset B => H.card ≤ D).card ≤
      (univ : Finset (Fin D → Option B)).card := by
    refine Finset.card_le_card_of_surjOn
      (fun f : Fin D → Option B => (univ.filter fun b : B => ∃ i, f i = some b)) ?_
    intro H hH
    have hHD : H.card ≤ D := by simpa using hH
    let e : Fin H.card ≃ H := H.equivFin.symm
    let f : Fin D → Option B := fun i =>
      if h : (i : ℕ) < H.card then some (e ⟨i, h⟩ : B) else none
    refine ⟨f, by simp, ?_⟩
    ext b
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : (i : ℕ) < H.card
      · simp only [f, h, dite_true, Option.some.injEq] at hi
        rw [← hi]; exact (e ⟨i, h⟩).2
      · simp [f, h] at hi
    · intro hb
      have hlt : (e.symm ⟨b, hb⟩ : ℕ) < D := lt_of_lt_of_le (e.symm ⟨b, hb⟩).2 hHD
      refine ⟨⟨e.symm ⟨b, hb⟩, hlt⟩, ?_⟩
      simp [f]
  simpa [Fintype.card_fun, Fintype.card_option] using key

/-! ### Degrees -/

/-- Markov: the number of vertices of degree `> D` times `D` is at most the degree sum. -/
theorem mul_card_high_le (Γ : A → Finset B) (D : ℕ) :
    D * (univ.filter fun a => D < (Γ a).card).card ≤ ∑ a, (Γ a).card := by
  calc D * (univ.filter fun a => D < (Γ a).card).card
      = ∑ _a ∈ univ.filter (fun a => D < (Γ a).card), D := by simp [mul_comm]
    _ ≤ ∑ a ∈ univ.filter (fun a => D < (Γ a).card), (Γ a).card :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2.le
    _ ≤ ∑ a, (Γ a).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- If the degree sum is at most `D * |A| / 4` and at most a quarter of the vertices have degree
zero, then at least half of the vertices have degree between `1` and `D`. -/
theorem card_le_two_mul_card_mid (Γ : A → Finset B) (D : ℕ) (hD : 0 < D)
    (hsum : 4 * ∑ a, (Γ a).card ≤ D * Fintype.card A)
    (hzero : 4 * (univ.filter fun a => (Γ a).card = 0).card ≤ Fintype.card A) :
    Fintype.card A ≤
      2 * (univ.filter fun a => 1 ≤ (Γ a).card ∧ (Γ a).card ≤ D).card := by
  have hhigh : 4 * (univ.filter fun a => D < (Γ a).card).card ≤ Fintype.card A := by
    have := mul_card_high_le Γ D
    by_contra hcon
    replace hcon := not_le.mp hcon
    have h2 : D * Fintype.card A < D * (4 * (univ.filter fun a => D < (Γ a).card).card) :=
      Nat.mul_lt_mul_of_pos_left hcon hD
    nlinarith
  have hsub : (univ : Finset A) ⊆
      (univ.filter fun a => (Γ a).card = 0) ∪ (univ.filter fun a => D < (Γ a).card) ∪
        (univ.filter fun a => 1 ≤ (Γ a).card ∧ (Γ a).card ≤ D) := by
    intro a _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  have hcover : Fintype.card A ≤
      (univ.filter fun a => (Γ a).card = 0).card +
      (univ.filter fun a => D < (Γ a).card).card +
      (univ.filter fun a => 1 ≤ (Γ a).card ∧ (Γ a).card ≤ D).card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-! ### A concentrated neighbourhood fibre -/

/-- Pigeonhole: some nonempty neighbourhood `H` of size at most `D` is the exact neighbourhood of
at least a `1 / (2 * (|B| + 1) ^ D)` fraction of the vertices. -/
theorem exists_big_fibre (Γ : A → Finset B) (D : ℕ) (hA : 0 < Fintype.card A)
    (hmid : Fintype.card A ≤
      2 * (univ.filter fun a => 1 ≤ (Γ a).card ∧ (Γ a).card ≤ D).card) :
    ∃ H : Finset B, H.Nonempty ∧ H.card ≤ D ∧
      Fintype.card A ≤
        2 * (Fintype.card B + 1) ^ D * (univ.filter fun a => Γ a = H).card := by
  classical
  set mid := univ.filter fun a => 1 ≤ (Γ a).card ∧ (Γ a).card ≤ D with hmid_def
  set t : Finset (Finset B) := univ.filter fun H => 1 ≤ H.card ∧ H.card ≤ D with ht
  have hmaps : ∀ a ∈ mid, Γ a ∈ t := by
    intro a ha
    simpa [hmid_def, ht] using ha
  have hmidpos : 0 < mid.card := by omega
  have ht_ne : t.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 hmidpos
    exact ⟨Γ a, hmaps a ha⟩
  have htcard : t.card ≤ (Fintype.card B + 1) ^ D := by
    refine le_trans (Finset.card_le_card ?_) (card_small_subsets_le (B := B) D)
    intro H hH
    simp only [ht, mem_filter, mem_univ, true_and] at hH ⊢
    exact hH.2
  by_contra hcon
  push Not at hcon
  have hfib : mid.card = ∑ H ∈ t, (mid.filter fun a => Γ a = H).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hlt : ∑ H ∈ t, 2 * (Fintype.card B + 1) ^ D * (mid.filter fun a => Γ a = H).card <
      ∑ _H ∈ t, Fintype.card A := by
    refine Finset.sum_lt_sum_of_nonempty ht_ne ?_
    intro H hH
    have hH' := hH
    simp only [ht, mem_filter, mem_univ, true_and] at hH'
    refine lt_of_le_of_lt ?_ (hcon H (Finset.card_pos.1 hH'.1) hH'.2)
    exact Nat.mul_le_mul_left _ (Finset.card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha.2)
  rw [← Finset.mul_sum, ← hfib, Finset.sum_const, smul_eq_mul] at hlt
  have : 2 * (Fintype.card B + 1) ^ D * mid.card < Fintype.card A * (Fintype.card B + 1) ^ D := by
    calc 2 * (Fintype.card B + 1) ^ D * mid.card < t.card * Fintype.card A := hlt
      _ ≤ (Fintype.card B + 1) ^ D * Fintype.card A := Nat.mul_le_mul_right _ htcard
      _ = _ := mul_comm _ _
  have hpow : 0 < (Fintype.card B + 1) ^ D := by positivity
  nlinarith

/-! ### The source uniform on a fibre -/

/-- The uniform law on the fibre `{a | Γ a = H}` of vertices with exact neighbourhood `H`. -/
noncomputable def fibreSource (Γ : A → Finset B) (H : Finset B) (a : A) : ℝ :=
  if Γ a = H then 1 / ((univ.filter fun a' => Γ a' = H).card : ℝ) else 0

theorem fibreSource_nonneg (Γ : A → Finset B) (H : Finset B) (a : A) :
    0 ≤ fibreSource Γ H a := by
  unfold fibreSource; split_ifs <;> positivity

theorem sum_fibreSource (Γ : A → Finset B) (H : Finset B)
    (hF : 0 < (univ.filter fun a => Γ a = H).card) : ∑ a, fibreSource Γ H a = 1 := by
  unfold fibreSource
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : ((univ.filter fun a => Γ a = H).card : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  field_simp

theorem fibreSource_le (Γ : A → Finset B) (H : Finset B) (a : A) :
    fibreSource Γ H a ≤ 1 / ((univ.filter fun a' => Γ a' = H).card : ℝ) := by
  unfold fibreSource; split_ifs
  · exact le_rfl
  · positivity

theorem fibreSource_ne_zero (Γ : A → Finset B) (H : Finset B) (hH : H.Nonempty)
    (a : A) (ha : fibreSource Γ H a ≠ 0) :
    (Γ a).Nonempty := by
  unfold fibreSource at ha
  split_ifs at ha with h
  · rw [h]; exact hH
  · exact absurd rfl ha

/-- The uniform-neighbour law of the fibre source is uniform on `H`. -/
theorem neighborLaw_fibreSource (Γ : A → Finset B) (H : Finset B)
    (hF : 0 < (univ.filter fun a => Γ a = H).card) (b : B) :
    neighborLaw Γ (fibreSource Γ H) b = if b ∈ H then 1 / (H.card : ℝ) else 0 := by
  unfold neighborLaw fibreSource
  have h1 : ∀ a, (if Γ a = H then 1 / ((univ.filter fun a' => Γ a' = H).card : ℝ) else 0) *
      (if b ∈ Γ a then 1 / ((Γ a).card : ℝ) else 0) =
      if Γ a = H then (1 / ((univ.filter fun a' => Γ a' = H).card : ℝ)) *
        (if b ∈ H then 1 / (H.card : ℝ) else 0) else 0 := by
    intro a
    by_cases h : Γ a = H
    · simp [h]
    · simp [h]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : ((univ.filter fun a => Γ a = H).card : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  field_simp

/-- The `L¹` distance from uniform of a law that is uniform on a nonempty set `H ⊆ B`. -/
theorem l1Dist_uniformOn (H : Finset B) (hH : H.Nonempty) :
    l1Dist (fun b : B => if b ∈ H then 1 / (H.card : ℝ) else 0) =
      2 * (1 - (H.card : ℝ) / Fintype.card B) := by
  unfold l1Dist
  have hHpos : (0 : ℝ) < H.card := by exact_mod_cast hH.card_pos
  have hHM : (H.card : ℝ) ≤ Fintype.card B := by exact_mod_cast Finset.card_le_univ H
  have hMpos : (0 : ℝ) < Fintype.card B := lt_of_lt_of_le hHpos hHM
  have h1 : ∀ b : B, |(if b ∈ H then 1 / (H.card : ℝ) else 0) - 1 / (Fintype.card B : ℝ)| =
      if b ∈ H then 1 / (H.card : ℝ) - 1 / (Fintype.card B : ℝ) else 1 / (Fintype.card B : ℝ) := by
    intro b
    by_cases h : b ∈ H
    · simp only [h, ↓reduceIte]
      exact abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hHpos hHM))
    · simp only [h, ↓reduceIte, zero_sub, abs_neg]
      exact abs_of_pos (by positivity)
  simp_rw [h1]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc : (univ.filter fun b : B => b ∉ H).card = Fintype.card B - H.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp
  have hc' : ((univ.filter fun b : B => b ∉ H).card : ℝ) = Fintype.card B - H.card := by
    rw [hc, Nat.cast_sub (Finset.card_le_univ H)]
  have hc2 : (univ.filter fun b : B => b ∈ H) = H := by ext; simp
  rw [hc2, hc']
  field_simp
  ring

/-- For nonempty `H` and a nonempty fibre `{a | Γ a = H}`, the neighbour law of the fibre source
is at `L¹` distance `2 * (1 - |H| / |B|)` from uniform. -/
theorem l1Dist_neighborLaw_fibreSource (Γ : A → Finset B) (H : Finset B) (hH : H.Nonempty)
    (hF : 0 < (univ.filter fun a => Γ a = H).card) :
    l1Dist (neighborLaw Γ (fibreSource Γ H)) = 2 * (1 - (H.card : ℝ) / Fintype.card B) := by
  have : neighborLaw Γ (fibreSource Γ H) =
      fun b : B => if b ∈ H then 1 / (H.card : ℝ) else 0 :=
    funext (neighborLaw_fibreSource Γ H hF)
  rw [this]
  exact l1Dist_uniformOn H hH

/-! ### The refutation -/

/-- Finite obstruction.  Let `Γ` be a finite bipartite graph with `D > 0`, degree sum at most
`D * |A| / 4`, and at most `|A| / 4` isolated left vertices.  If `0 < δ` and
`δ * (2 * (|B| + 1) ^ D) ≤ 1`, and `ε < 2 * (1 - D / |B|)`, then `Γ` is not a `(δ, ε)`-extractor
for `L¹` distance (for total variation, replace `ε` by `2 * ε`). -/
theorem not_isExtractor (Γ : A → Finset B) (D : ℕ) (hD : 0 < D) (hA : 0 < Fintype.card A)
    (hsum : 4 * ∑ a, (Γ a).card ≤ D * Fintype.card A)
    (hzero : 4 * (univ.filter fun a => (Γ a).card = 0).card ≤ Fintype.card A)
    (δ ε : ℝ) (hδ : 0 < δ) (hδ' : δ * (2 * ((Fintype.card B : ℝ) + 1) ^ D) ≤ 1)
    (hε : ε < 2 * (1 - (D : ℝ) / Fintype.card B)) :
    ¬ IsExtractor Γ δ ε := by
  intro hext
  obtain ⟨H, hHne, hHD, hbig⟩ :=
    exists_big_fibre Γ D hA (card_le_two_mul_card_mid Γ D hD hsum hzero)
  have hFpos : 0 < (univ.filter fun a => Γ a = H).card := by
    by_contra h0
    have : (univ.filter fun a => Γ a = H).card = 0 := by omega
    rw [this] at hbig
    omega
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hFpos' : (0 : ℝ) < (univ.filter fun a => Γ a = H).card := by exact_mod_cast hFpos
  have hbigR : (Fintype.card A : ℝ) ≤
      2 * ((Fintype.card B : ℝ) + 1) ^ D * (univ.filter fun a => Γ a = H).card := by
    exact_mod_cast hbig
  -- maximum atom
  have hatom : ∀ a, fibreSource Γ H a ≤ 1 / (δ * (Fintype.card A : ℝ)) := by
    intro a
    refine (fibreSource_le Γ H a).trans ?_
    rw [div_le_div_iff₀ hFpos' (by positivity)]
    nlinarith [hbigR, hδ, hApos]
  have hres := hext (fibreSource Γ H) (fibreSource_nonneg Γ H) (sum_fibreSource Γ H hFpos) hatom
    (fibreSource_ne_zero Γ H hHne)
  rw [l1Dist_neighborLaw_fibreSource Γ H hHne hFpos] at hres
  have hMpos : (0 : ℝ) < Fintype.card B := by
    have := hHne.card_pos
    have h2 : H.card ≤ Fintype.card B := Finset.card_le_univ H
    exact_mod_cast lt_of_lt_of_le this h2
  have hHD' : (H.card : ℝ) ≤ D := by exact_mod_cast hHD
  have : (H.card : ℝ) / Fintype.card B ≤ (D : ℝ) / Fintype.card B :=
    div_le_div_of_nonneg_right hHD' hMpos.le
  linarith

end ExtractorObstruction

end UniqueGames.KhotMoshkovitz
