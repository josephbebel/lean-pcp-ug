import Hardness.DRS.Averaging
import Hardness.DRS.Schrijver

/-!
# The Kneser graph, [DRS05, Lemma 2.2] and [DRS05, Corollary 2.3]

This file formalizes Lemma 2.2 and Corollary 2.3 of [DRS05] (Dinur–Regev–Smyth, *The Hardness of
3-Uniform Hypergraph Coloring*).

The Kneser graph `KG(n,s)` has the `s`-subsets of an `n`-element set `R` as its vertices, two of
them adjacent when they are disjoint.  Its vertex set is `rSubsets R s` below.  A Schrijver graph
`SG(n,s,π)` is the induced subgraph on the `π`-stable `s`-sets; here a permutation `π` of `[n]`
is replaced by an *embedding* `ι : ZMod k ↪ R` of a `k`-cycle into `R`, and the induced subgraph
is `cycleWindow k s ι`, the image under `ι` of the stable `s`-subsets of `ZMod k` (see
`Hardness.DRS.Cycle`).

Allowing `k < n` generalises the paper: DRS state Lemma 2.2 for
a palette of exactly `n - 2s + 1` colours, where the windows `cycleWindow n s ι` are the
Schrijver graphs on all of `R`.  A palette of `c < n - 2s + 1` colours is *not* covered by their
bound `2/((n-2s+1) * C(n,s)_stab)`, which can be far smaller than the `|R|^{-(c+1)}` that the
application in `Hardness.FourToOne` needs; windowing down to `k = 2s + c - 1`, where the palette
is again critical, restores it.  The whole point of the averaging argument — that a uniformly random
window followed by a uniformly random vertex of it is a uniformly random vertex of `KG(n,s)` —
is unaffected by the size of the window.

Main results:
* `exists_color_windowed` — the windowed form of Lemma 2.2, in multiplicative `ℕ` form;
* `lemma2_2` — [DRS05, Lemma 2.2] verbatim (`k = n`, palette `n - 2s + 1`);
* `corollary2_3` — [DRS05, Corollary 2.3] verbatim;
* `drs05_corollary2_3` — the form used by `Hardness.FourToOne.AppendixA.Layered.drs05_lemma2_2`.
-/

namespace Hardness.DRS

open Finset

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The vertices of the Kneser graph `KG(|R|, r)`: the `r`-element subsets of `R`. -/
def rSubsets (R : Type*) [Fintype R] [DecidableEq R] (r : ℕ) : Finset (Finset R) :=
  (Finset.univ : Finset R).powersetCard r

/-- The fraction of `r`-element subsets of `R` satisfying `P`. -/
noncomputable def subsetFraction (R : Type*) [Fintype R] [DecidableEq R] (r : ℕ)
    (P : Finset R → Prop) : ℝ :=
  letI := Classical.decPred P
  (((rSubsets R r).filter P).card : ℝ) / ((rSubsets R r).card : ℝ)

theorem mem_rSubsets {r : ℕ} {S : Finset R} : S ∈ rSubsets R r ↔ S.card = r := by
  simp [rSubsets, Finset.mem_powersetCard]

theorem card_rSubsets (r : ℕ) : (rSubsets R r).card = Nat.choose (Fintype.card R) r := by
  rw [rSubsets, Finset.card_powersetCard, Finset.card_univ]

theorem card_rSubsets_pos {r : ℕ} (hr : r ≤ Fintype.card R) : 0 < (rSubsets R r).card := by
  rw [card_rSubsets]
  exact Nat.choose_pos hr

/-! ### Schrijver graphs inside the Kneser graph -/

/-- The Schrijver graph `SG(k, r, ι)` sitting inside `KG(|R|, r)`: the images under the cyclic
embedding `ι : ZMod k ↪ R` of the stable `r`-subsets of the `k`-cycle.  For `k = |R|` — when `ι`
is a bijection, i.e. a permutation `π` of `R` — this is the paper's `SG(n, r, π)`. -/
def cycleWindow (k r : ℕ) [NeZero k] (ι : ZMod k ↪ R) : Finset (Finset R) :=
  (stableSubsets k r).image fun T => T.map ι

variable {k r : ℕ} [NeZero k]

omit [Fintype R] in
theorem mem_cycleWindow {ι : ZMod k ↪ R} {S : Finset R} :
    S ∈ cycleWindow k r ι ↔ ∃ T ∈ stableSubsets k r, T.map ι = S := by
  simp [cycleWindow]

omit [Fintype R] in
/-- Every Schrijver window has the same number of vertices, namely `C(k,r)_stab`. -/
theorem card_cycleWindow (ι : ZMod k ↪ R) :
    (cycleWindow k r ι).card = (stableSubsets k r).card :=
  Finset.card_image_of_injective _ (Finset.map_injective ι)

theorem cycleWindow_subset (ι : ZMod k ↪ R) : cycleWindow k r ι ⊆ rSubsets R r := by
  intro S hS
  obtain ⟨T, hT, rfl⟩ := mem_cycleWindow.1 hS
  rw [mem_rSubsets, Finset.card_map]
  exact card_eq_of_mem_stableSubsets hT

omit [Fintype R] in
/-- Transporting a window along a permutation of `R`. -/
theorem mem_cycleWindow_trans {σ : Equiv.Perm R} {ι : ZMod k ↪ R} {S : Finset R} :
    S.map σ.toEmbedding ∈ cycleWindow k r (ι.trans σ.toEmbedding) ↔ S ∈ cycleWindow k r ι := by
  simp only [mem_cycleWindow]
  constructor
  · rintro ⟨T, hT, hTeq⟩
    refine ⟨T, hT, ?_⟩
    rw [← Finset.map_map] at hTeq
    exact Finset.map_injective _ hTeq
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, by rw [Finset.map_map]⟩

/-- **Every vertex of `KG(|R|, r)` lies in the same number of Schrijver windows.**  This is the
second ingredient of the averaging argument ("each vertex of `KG(n,s)` is contained in the same
number of `SG(n,s,π)`"), and it holds because the symmetric group of `R` acts transitively on
`r`-subsets. -/
theorem card_filter_cycleWindow_eq {S S' : Finset R} (h : S.card = S'.card) :
    (Finset.univ.filter fun ι : ZMod k ↪ R => S ∈ cycleWindow k r ι).card
      = (Finset.univ.filter fun ι : ZMod k ↪ R => S' ∈ cycleWindow k r ι).card := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S S' h
  refine Finset.card_equiv (Equiv.embeddingCongr (Equiv.refl (ZMod k)) σ) fun ι => ?_
  have happ : (Equiv.embeddingCongr (Equiv.refl (ZMod k)) σ) ι = ι.trans σ.toEmbedding := by
    ext i
    simp [Equiv.embeddingCongr]
  rw [Finset.mem_filter, Finset.mem_filter, happ, ← hσ]
  simp [mem_cycleWindow_trans]

/-! ### The windowed form of Lemma 2.2 -/

/-- **[DRS05, Lemma 2.2], windowed form.**  Fix a `c`-colouring of the vertices of
`KG(|R|, r)` and a cycle length `k ≤ |R|` for which the palette is at most critical,
`c ≤ k - 2r + 1`.  Then some colour `γ` is used on two disjoint `r`-sets and on at least a
`2/(c * C(k,r)_stab)` fraction of all `r`-sets.

The proof is the paper's: Schrijver's theorem gives a monochromatic edge in every window; one
colour `γ` serves at least a `1/c` fraction of the windows (pigeonhole); and since all windows
have the same size and every vertex lies in the same number of windows, picking a random window
and then a random vertex of it picks a uniformly random vertex of `KG(|R|, r)`
(`two_mul_card_le_of_blocks`). -/
theorem exists_color_windowed {c : ℕ} (hr : 1 ≤ r) (hc : 0 < c) (hck : c + 2 * r ≤ k + 1)
    (hkR : k ≤ Fintype.card R) (f : Finset R → Fin c) :
    ∃ γ : Fin c,
      2 * (rSubsets R r).card
          ≤ c * (stableSubsets k r).card * ((rSubsets R r).filter fun S => f S = γ).card ∧
        ∃ S₁ ∈ rSubsets R r, ∃ S₂ ∈ rSubsets R r, Disjoint S₁ S₂ ∧ f S₁ = γ ∧ f S₂ = γ := by
  classical
  have hrR : r ≤ Fintype.card R := by omega
  have hIpos : 0 < Fintype.card (ZMod k ↪ R) := by
    rw [Fintype.card_pos_iff]
    exact Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; exact hkR)
  -- Schrijver's theorem in each window
  have key : ∀ ι : ZMod k ↪ R, ∃ γ : Fin c, ∃ S₁ ∈ cycleWindow k r ι,
      ∃ S₂ ∈ cycleWindow k r ι, Disjoint S₁ S₂ ∧ S₁ ≠ S₂ ∧ f S₁ = γ ∧ f S₂ = γ := by
    intro ι
    obtain ⟨T₁, hT₁, T₂, hT₂, hdisj, hcol⟩ :=
      exists_monochromatic_stable_pair hr hc hck (fun T => f (T.map ι))
    have hcard₁ : (T₁.map ι).card = r := by
      rw [Finset.card_map, card_eq_of_mem_stableSubsets hT₁]
    have hdisj' : Disjoint (T₁.map ι) (T₂.map ι) := (Finset.disjoint_map ι).2 hdisj
    have hne : T₁.map ι ≠ T₂.map ι := by
      intro heq
      rw [heq, disjoint_self] at hdisj'
      rw [heq, hdisj'] at hcard₁
      simp at hcard₁
      omega
    exact ⟨f (T₁.map ι), T₁.map ι, mem_cycleWindow.2 ⟨T₁, hT₁, rfl⟩, T₂.map ι,
      mem_cycleWindow.2 ⟨T₂, hT₂, rfl⟩, hdisj', hne, rfl, hcol.symm⟩
  choose g W₁ hW₁ W₂ hW₂ hWdisj hWne hWcol₁ hWcol₂ using key
  -- one colour serves at least a `1/c` fraction of the windows
  obtain ⟨γ, hγ⟩ := exists_large_fiber hc g
  set J : Finset (ZMod k ↪ R) := Finset.univ.filter fun ι => g ι = γ with hJ_def
  have hJne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro hJ0
    rw [hJ0] at hγ
    simp at hγ
    omega
  obtain ⟨ι₀, hι₀⟩ := hJne
  rw [hJ_def, Finset.mem_filter] at hι₀
  refine ⟨γ, ?_, W₁ ι₀, cycleWindow_subset ι₀ (hW₁ ι₀), W₂ ι₀, cycleWindow_subset ι₀ (hW₂ ι₀),
    hWdisj ι₀, by rw [hWcol₁ ι₀, hι₀.2], by rw [hWcol₂ ι₀, hι₀.2]⟩
  -- the averaging argument
  obtain ⟨S₀, hS₀⟩ : (rSubsets R r).Nonempty := by
    rw [rSubsets, Finset.powersetCard_nonempty, Finset.card_univ]
    exact hrR
  refine two_mul_card_le_of_blocks (B := fun ι : ZMod k ↪ R => cycleWindow k r ι)
    (m := (stableSubsets k r).card)
    (d := (Finset.univ.filter fun ι : ZMod k ↪ R => S₀ ∈ cycleWindow k r ι).card)
    hIpos cycleWindow_subset card_cycleWindow ?_ (Finset.filter_subset _ _) J hγ ?_
  · intro S hS
    exact card_filter_cycleWindow_eq
      (by rw [mem_rSubsets.1 hS, mem_rSubsets.1 hS₀])
  · intro ι hι
    rw [hJ_def, Finset.mem_filter] at hι
    have hmem : ∀ i ∈ ({W₁ ι, W₂ ι} : Finset (Finset R)),
        i ∈ cycleWindow k r ι ∩ (rSubsets R r).filter fun S => f S = γ := by
      intro i hi
      have hstep : ∀ (S : Finset R), S ∈ cycleWindow k r ι → f S = γ →
          i = S → i ∈ cycleWindow k r ι ∩ (rSubsets R r).filter fun S => f S = γ := by
        rintro S hS hfS rfl
        exact Finset.mem_inter.2 ⟨hS, Finset.mem_filter.2 ⟨cycleWindow_subset ι hS, hfS⟩⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hstep (W₁ ι) (hW₁ ι) (by rw [hWcol₁ ι, hι.2]) rfl
      · rw [Finset.mem_singleton] at hi
        exact hstep (W₂ ι) (hW₂ ι) (by rw [hWcol₂ ι, hι.2]) hi
    calc 2 = ({W₁ ι, W₂ ι} : Finset (Finset R)).card := (Finset.card_pair (hWne ι)).symm
      _ ≤ _ := Finset.card_le_card hmem

/-! ### Real-valued fractions -/

theorem subsetFraction_eq {r : ℕ} (P : Finset R → Prop) [DecidablePred P] :
    subsetFraction R r P = (((rSubsets R r).filter P).card : ℝ) / ((rSubsets R r).card : ℝ) := by
  unfold subsetFraction
  congr 3
  exact Finset.filter_congr_decidable _ _ _

theorem subsetFraction_eq_one {r : ℕ} {P : Finset R → Prop} (hr : r ≤ Fintype.card R)
    (hP : ∀ S ∈ rSubsets R r, P S) : subsetFraction R r P = 1 := by
  classical
  rw [subsetFraction_eq, Finset.filter_true_of_mem hP]
  exact div_self (by exact_mod_cast (card_rSubsets_pos hr).ne')

/-- The multiplicative `ℕ` form of a fraction bound is the real one. -/
theorem two_div_le_div_of_two_mul_le {A F cm : ℕ} (hA : 0 < A) (h : 2 * A ≤ cm * F) :
    (2 : ℝ) / (cm : ℝ) ≤ (F : ℝ) / (A : ℝ) := by
  have hcm : 0 < cm := by
    rcases Nat.eq_zero_or_pos cm with rfl | h'
    · simp at h; omega
    · exact h'
  rw [div_le_div_iff₀ (by exact_mod_cast hcm) (by exact_mod_cast hA)]
  have h' : (2 * A : ℕ) ≤ F * cm := by rw [mul_comm F cm]; exact h
  exact_mod_cast h'

/-! ### [DRS05, Lemma 2.2] and [DRS05, Corollary 2.3] -/

/-- **[DRS05, Lemma 2.2].**  *In any colouring of `KG(n,s)` by `n - 2s + 1` colours there exists
a monochromatic edge whose colour is used in at least a `2/((n-2s+1) C(n,s)_stab)` fraction of
the vertices.*

Here `n = |R|`, `s = r`, and `(stableSubsets n r).card` is `C(n,s)_stab`.  The palette size
`n - 2s + 1` is one below `χ(KG(n,s)) = n - 2s + 2`, without which the statement is false (a
proper colouring has no monochromatic edge at all). -/
theorem lemma2_2 {n : ℕ} [NeZero n] (hn : Fintype.card R = n) (hr : 1 ≤ r) (h2r : 2 * r ≤ n)
    (f : Finset R → Fin (n - 2 * r + 1)) :
    ∃ γ : Fin (n - 2 * r + 1),
      (2 : ℝ) / ((n - 2 * r + 1 : ℕ) * (stableSubsets n r).card : ℕ)
          ≤ subsetFraction R r (fun S => f S = γ) ∧
        ∃ S₁ ∈ rSubsets R r, ∃ S₂ ∈ rSubsets R r, Disjoint S₁ S₂ ∧ f S₁ = γ ∧ f S₂ = γ := by
  classical
  obtain ⟨γ, hfrac, hpair⟩ :=
    exists_color_windowed (R := R) (k := n) (r := r) (c := n - 2 * r + 1) hr
      (Nat.succ_pos _) (by omega) (by omega) f
  refine ⟨γ, ?_, hpair⟩
  rw [subsetFraction_eq]
  refine two_div_le_div_of_two_mul_le (card_rSubsets_pos (by omega)) ?_
  rw [Nat.mul_assoc] at hfrac ⊢
  exact hfrac

/-- **[DRS05, Corollary 2.3].**  In any colouring of `KG(n,s)` by `n - 2s + 1` colours there is a
colour which (1) is used on at least a `2/((n-2s+1) C(n, n-2s))` fraction of the vertices and
(2) is used on two disjoint `s`-sets.

This is `lemma2_2` combined with `claim2_1`.  As in Claim 2.1 we need `2s < n`. -/
theorem corollary2_3 {n : ℕ} [NeZero n] (hn : Fintype.card R = n) (hr : 1 ≤ r) (h2r : 2 * r < n)
    (f : Finset R → Fin (n - 2 * r + 1)) :
    ∃ γ : Fin (n - 2 * r + 1),
      (2 : ℝ) / ((n - 2 * r + 1 : ℕ) * Nat.choose n (n - 2 * r) : ℕ)
          ≤ subsetFraction R r (fun S => f S = γ) ∧
        ∃ S₁ ∈ rSubsets R r, ∃ S₂ ∈ rSubsets R r, Disjoint S₁ S₂ ∧ f S₁ = γ ∧ f S₂ = γ := by
  obtain ⟨γ, hfrac, hpair⟩ := lemma2_2 hn hr (by omega) f
  refine ⟨γ, le_trans ?_ hfrac, hpair⟩
  have hmono : ((n - 2 * r + 1) * (stableSubsets n r).card : ℕ)
      ≤ ((n - 2 * r + 1) * Nat.choose n (n - 2 * r) : ℕ) :=
    Nat.mul_le_mul_left _ (claim2_1 h2r)
  have hpos : (0 : ℝ) < ((n - 2 * r + 1) * (stableSubsets n r).card : ℕ) := by
    have : 0 < (stableSubsets n r).card := by
      rcases Nat.eq_zero_or_pos (stableSubsets n r).card with h0 | h
      · exfalso
        obtain ⟨-, -, T, hT, -, -⟩ :=
          exists_monochromatic_stable_pair (k := n) (r := r) (c := n - 2 * r + 1) hr
            (Nat.succ_pos _) (by omega) (fun _ => 0)
        rw [Finset.card_eq_zero] at h0
        simp [h0] at hT
      · exact h
    exact_mod_cast Nat.mul_pos (Nat.succ_pos _) this
  exact div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hmono)

/-- A multiplicative `ℕ` bound `A ≤ m * F` is the fraction bound `1/m ≤ F/A`. -/
theorem inv_le_div_of_card_le {A F m : ℕ} (hA : 0 < A) (h : A ≤ m * F) :
    ((m : ℝ))⁻¹ ≤ (F : ℝ) / (A : ℝ) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · simp at h; omega
    · exact h'
  rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hA)]
  have h' : (1 * A : ℕ) ≤ F * m := by rw [one_mul, mul_comm F m]; exact h
  exact_mod_cast h'

/-- **[DRS05, Corollary 2.3], in the form used by
`Hardness.FourToOne.AppendixA.Layered.drs05_lemma2_2`.**

In any colouring of the `r`-subsets of `R` by `c` colours, where the palette is at most critical
(`hcr : c + 2r ≤ |R| + 1`, i.e. `c ≤ |R| - 2r + 1 < χ(KG(|R|,r))`), there is a colour used on
two disjoint `r`-subsets and on at least an `|R|^{-(c+1)}` fraction of all `r`-subsets.

`hcr` cannot be dropped: at `R = Fin 4`, `c = r = 2` the colouring "does `S` contain `0`?" is a
proper `2`-colouring of `KG(4,2)`, so no colour is used on two disjoint `2`-subsets (see
`Hardness.FourToOne.AppendixA.Layered.not_drs05_lemma2_2_of_large_palette`).

Note that this is *not* a direct instance of `corollary2_3`, whose bound
`2/((n-2r+1) C(n,n-2r))` is weaker than `|R|^{-(c+1)}` once `c` is much smaller than
`n - 2r + 1`.  The extra ingredient is the window `k = 2r + c - 1`, on which the palette is again
critical; see `exists_color_windowed`. -/
theorem drs05_corollary2_3 (c r : ℕ) (hc : 0 < c) (hr : 2 * r ≤ Fintype.card R)
    (hR : 0 < Fintype.card R) (hcr : c + 2 * r ≤ Fintype.card R + 1) (f : Finset R → Fin c) :
    ∃ γ : Fin c,
      ((Fintype.card R : ℝ) ^ (c + 1))⁻¹ ≤ subsetFraction R r (fun S => f S = γ) ∧
      ∃ S₁ ∈ rSubsets R r, ∃ S₂ ∈ rSubsets R r,
        Disjoint S₁ S₂ ∧ f S₁ = γ ∧ f S₂ = γ := by
  classical
  have hone : ((Fintype.card R : ℝ) ^ (c + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hR))
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · -- `r = 0`: the only `0`-subset is `∅`, and `∅` is disjoint from itself
    have h0 : rSubsets R 0 = {∅} := by rw [rSubsets, Finset.powersetCard_zero]
    have hfrac : subsetFraction R 0 (fun S => f S = f ∅) = 1 := by
      refine subsetFraction_eq_one (by omega) ?_
      intro S hS
      rw [h0, Finset.mem_singleton] at hS
      rw [hS]
    refine ⟨f ∅, ?_, ∅, by rw [h0]; simp, ∅, by rw [h0]; simp,
      Finset.disjoint_empty_left _, rfl, rfl⟩
    rw [hfrac]
    exact hone
  by_cases hc1 : c = 1
  · -- a palette of one colour: every colour class is everything, and `2r ≤ |R|` supplies an edge
    subst hc1
    obtain ⟨A, -, hAcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset R)) (n := 2 * r)
        (by simpa using hr)
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (s := A) (n := r) (by omega)
    have hcard2 : (A \ B).card = r := by
      rw [Finset.card_sdiff_of_subset hBsub, hAcard, hBcard]; omega
    have hfrac : subsetFraction R r (fun S => f S = f B) = 1 :=
      subsetFraction_eq_one (by omega) fun S _ => Subsingleton.elim _ _
    refine ⟨f B, ?_, B, mem_rSubsets.2 hBcard, A \ B, mem_rSubsets.2 hcard2,
      Finset.disjoint_sdiff, rfl, Subsingleton.elim _ _⟩
    rw [hfrac]
    exact hone
  -- the main case: `2 ≤ c` and `1 ≤ r`, so the window `k = 2r + c - 1` has `2r < k ≤ |R|`
  have hc2 : 2 ≤ c := by omega
  set n := Fintype.card R with hn
  set k := 2 * r + c - 1 with hk
  have : NeZero k := ⟨by omega⟩
  obtain ⟨γ, hfrac, hpair⟩ :=
    exists_color_windowed (R := R) (k := k) (r := r) (c := c) hr1 hc (by omega) (by omega) f
  refine ⟨γ, ?_, hpair⟩
  -- Claim 2.1 bounds the number of vertices of a window by `C(k, c-1) ≤ n^(c-1)`
  have hmn : (stableSubsets k r).card ≤ n ^ (c - 1) := by
    calc (stableSubsets k r).card ≤ Nat.choose k (k - 2 * r) := claim2_1 (by omega)
      _ = Nat.choose k (c - 1) := by rw [show k - 2 * r = c - 1 by omega]
      _ ≤ k ^ (c - 1) := Nat.choose_le_pow _ _
      _ ≤ n ^ (c - 1) := Nat.pow_le_pow_left (by omega) _
  have hcm : c * (stableSubsets k r).card ≤ n ^ c := by
    calc c * (stableSubsets k r).card ≤ n * n ^ (c - 1) := Nat.mul_le_mul (by omega) hmn
      _ = n ^ (c - 1 + 1) := by rw [pow_succ]; ring
      _ = n ^ c := by rw [show c - 1 + 1 = c by omega]
  have hA : 0 < (rSubsets R r).card := card_rSubsets_pos (by omega)
  have hfinal : (rSubsets R r).card
      ≤ n ^ (c + 1) * ((rSubsets R r).filter fun S => f S = γ).card := by
    calc (rSubsets R r).card ≤ 2 * (rSubsets R r).card := by omega
      _ ≤ c * (stableSubsets k r).card * ((rSubsets R r).filter fun S => f S = γ).card := hfrac
      _ ≤ n ^ c * ((rSubsets R r).filter fun S => f S = γ).card :=
          Nat.mul_le_mul_right _ hcm
      _ ≤ n ^ (c + 1) * ((rSubsets R r).filter fun S => f S = γ).card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [subsetFraction_eq]
  have hres := inv_le_div_of_card_le (m := n ^ (c + 1)) hA hfinal
  rwa [Nat.cast_pow] at hres

end Hardness.DRS
