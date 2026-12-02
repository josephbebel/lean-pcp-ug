import Slice.LowDegreeTest.Lemma61.Claim64Probability

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-!
# TR26-152 Lemma 6.1: the final error count, matching case

The last counting step in the proof of Lemma 6.1 of TR26-152 (Amireddy, Behera, Srinivasan,
Sudan, Willumsgaard, *Low-Degree Testing Over Boolean Slices*), for a matching of `t` edges in
canonical position. Points outside every set `S_i = {y_{2i} ≠ y_{2i+1}}` are bounded by
Claim 6.4; the error inside `⋃ S_i` is bounded by the sum of the local errors, since the `S_i`
overlap. Each `S_i` has density `n₀/(2n₀-1)`, which gives the extra factor `t·n₀/(2n₀-1)` of
the corrected Lemma 6.1 (`ERRATA.md`, E221).
-/

/-- The set `S_i` of points whose slice part takes different values at the two endpoints
`2i` and `2i+1` of the `i`-th matching edge. -/
def claim61_matchingSet {n₁ n₀ t : ℕ} (htn : t ≤ n₀) (i : Fin t) :
    Finset (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
  (Finset.univ : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)).filter
    (fun z =>
      ¬ (claim64_pairCoordinate htn i 0 ∈ z.2.val ↔
        claim64_pairCoordinate htn i 1 ∈ z.2.val))

/-- The union `⋃_i S_i` of the sets `claim61_matchingSet`. -/
def claim61_matchingSetUnion {n₁ n₀ t : ℕ} (htn : t ≤ n₀) :
    Finset (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
  (Finset.univ : Finset (Fin t)).biUnion (claim61_matchingSet htn)

lemma claim61_slice_mismatch_card
    {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) :
    ((Finset.univ : Finset (Slice (2 * n) n)).filter
      (fun T => ¬ (a ∈ T.val ↔ b ∈ T.val))).card =
      2 * (2 * n - 2).choose (n - 1) := by
  classical
  have hn : 1 ≤ n := by
    have ha := a.isLt
    omega
  have hpq₁ : Disjoint ({a} : Finset (Fin (2 * n))) {b} := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp_all
  have hpq₂ : Disjoint ({b} : Finset (Fin (2 * n))) {a} := by
    rw [Finset.disjoint_left]
    intro x hxb hxa
    simp_all
  have hpr : ({a} : Finset (Fin (2 * n))).card ≤ n := by
    simpa using hn
  have h₁block := claim64_fixed_membership_card
    (N := 2 * n) (r := n) ({a} : Finset (Fin (2 * n)))
      ({b} : Finset (Fin (2 * n))) hpq₁ hpr
  have h₂block := claim64_fixed_membership_card
    (N := 2 * n) (r := n) ({b} : Finset (Fin (2 * n)))
      ({a} : Finset (Fin (2 * n))) hpq₂ hpr
  have hinter : ∀ (S : Finset (Fin (2 * n))) (c : Fin (2 * n)),
      c ∉ S ↔ S ∩ {c} = ∅ := by
    intro S c
    constructor
    · intro hc
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxs, hxc⟩
        have hxeq : x = c := Finset.mem_singleton.mp hxc
        subst x
        exact (hc hxs).elim
      · intro hx
        have : False := by simp at hx
        exact this.elim
    · intro h hc
      have hmem : c ∈ S ∩ {c} :=
        Finset.mem_inter.mpr ⟨hc, by simp⟩
      rw [h] at hmem
      simp at hmem
  have h₁ :
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => a ∈ T.val ∧ b ∉ T.val)).card =
        (2 * n - 2).choose (n - 1) := by
    calc
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => a ∈ T.val ∧ b ∉ T.val)).card =
          ((blocks (2 * n) n).filter
            (fun S : Finset (Fin (2 * n)) => a ∈ S ∧ b ∉ S)).card :=
        claim64_slice_filter_val_card
          (N := 2 * n) (r := n)
          (Q := fun S : Finset (Fin (2 * n)) => a ∈ S ∧ b ∉ S)
      _ = (2 * n - 2).choose (n - 1) := by
        have hfilter :
            (blocks (2 * n) n).filter
                (fun S : Finset (Fin (2 * n)) => a ∈ S ∧ b ∉ S) =
              (blocks (2 * n) n).filter
                (fun S : Finset (Fin (2 * n)) =>
                  {a} ⊆ S ∧ S ∩ {b} = ∅) := by
          ext S
          simp only [Finset.mem_filter, mem_blocks]
          constructor
          · rintro ⟨⟨hsub, hcard⟩, haS, hbS⟩
            refine ⟨⟨hsub, hcard⟩, ?_, ?_⟩
            · simpa [Finset.subset_iff] using haS
            · exact (hinter S b).mp hbS
          · rintro ⟨⟨hsub, hcard⟩, haS, hbempty⟩
            refine ⟨⟨hsub, hcard⟩, ?_, ?_⟩
            · simpa [Finset.subset_iff] using haS
            · exact (hinter S b).mpr hbempty
        rw [hfilter]
        have htop :
            2 * n - ({a} : Finset (Fin (2 * n))).card -
                ({b} : Finset (Fin (2 * n))).card = 2 * n - 2 := by
          simp; omega
        have hbot : n - ({a} : Finset (Fin (2 * n))).card = n - 1 := by
          simp
        rw [htop, hbot] at h₁block
        exact h₁block
  have h₂ :
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => b ∈ T.val ∧ a ∉ T.val)).card =
        (2 * n - 2).choose (n - 1) := by
    calc
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => b ∈ T.val ∧ a ∉ T.val)).card =
          ((blocks (2 * n) n).filter
            (fun S : Finset (Fin (2 * n)) => b ∈ S ∧ a ∉ S)).card :=
        claim64_slice_filter_val_card
          (N := 2 * n) (r := n)
          (Q := fun S : Finset (Fin (2 * n)) => b ∈ S ∧ a ∉ S)
      _ = (2 * n - 2).choose (n - 1) := by
        have hfilter :
            (blocks (2 * n) n).filter
                (fun S : Finset (Fin (2 * n)) => b ∈ S ∧ a ∉ S) =
              (blocks (2 * n) n).filter
                (fun S : Finset (Fin (2 * n)) =>
                  {b} ⊆ S ∧ S ∩ {a} = ∅) := by
          ext S
          simp only [Finset.mem_filter, mem_blocks]
          constructor
          · rintro ⟨⟨hsub, hcard⟩, hbS, haS⟩
            refine ⟨⟨hsub, hcard⟩, ?_, ?_⟩
            · simpa [Finset.subset_iff] using hbS
            · exact (hinter S a).mp haS
          · rintro ⟨⟨hsub, hcard⟩, hbS, haempty⟩
            refine ⟨⟨hsub, hcard⟩, ?_, ?_⟩
            · simpa [Finset.subset_iff] using hbS
            · exact (hinter S a).mpr haempty
        rw [hfilter]
        have htop :
            2 * n - ({b} : Finset (Fin (2 * n))).card -
                ({a} : Finset (Fin (2 * n))).card = 2 * n - 2 := by
          simp; omega
        have hbot : n - ({b} : Finset (Fin (2 * n))).card = n - 1 := by
          simp
        rw [htop, hbot] at h₂block
        exact h₂block
  let F₁ : Finset (Slice (2 * n) n) :=
    (Finset.univ : Finset (Slice (2 * n) n)).filter
      (fun T => a ∈ T.val ∧ b ∉ T.val)
  let F₂ : Finset (Slice (2 * n) n) :=
    (Finset.univ : Finset (Slice (2 * n) n)).filter
      (fun T => b ∈ T.val ∧ a ∉ T.val)
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    exact hT₁.2 hT₂.1
  have hunion :
      (Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => ¬ (a ∈ T.val ↔ b ∈ T.val)) = F₁ ∪ F₂ := by
    ext T
    simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro h
      by_cases ha : a ∈ T.val <;> by_cases hb : b ∈ T.val
      · exfalso
        exact h (iff_of_true ha hb)
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
      · exfalso
        exact h (iff_of_false ha hb)
    · intro h
      rcases h with h | h
      · exact fun heq => h.2 (heq.mp h.1)
      · exact fun heq => h.2 (heq.mpr h.1)
  rw [hunion, Finset.card_union_of_disjoint hdisj, h₁, h₂]
  ring

lemma claim61_matching_choose_identity {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1) * (2 * (2 * n - 2).choose (n - 1)) =
      n * (2 * n).choose n := by
  have heq1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  have heq2 : n - 1 + 1 = n := by omega
  have heq3 : 2 * n - 1 + 1 = 2 * n := by omega
  have hsmall := Nat.add_one_mul_choose_eq (2 * n - 2) (n - 1)
  rw [heq1, heq2] at hsmall
  have hlarge := Nat.add_one_mul_choose_eq (2 * n - 1) (n - 1)
  rw [heq3, heq2] at hlarge
  have hsymm : (2 * n - 1).choose n =
      (2 * n - 1).choose (n - 1) := by
    have h := Nat.choose_symm (n := 2 * n - 1) (k := n) (by omega)
    rw [show 2 * n - 1 - n = n - 1 by omega] at h
    exact h.symm
  calc
    (2 * n - 1) * (2 * (2 * n - 2).choose (n - 1)) =
        2 * ((2 * n - 1) * (2 * n - 2).choose (n - 1)) := by ring
    _ = 2 * ((2 * n - 1).choose n * n) := by rw [hsmall]
    _ = 2 * ((2 * n - 1).choose (n - 1) * n) := by rw [hsymm]
    _ = (2 * n) * (2 * n - 1).choose (n - 1) := by ring
    _ = (2 * n).choose n * n := hlarge
    _ = n * (2 * n).choose n := by ring

lemma claim61_matchingSet_card
    {n₁ n₀ t : ℕ} (htn : t ≤ n₀) (i : Fin t) :
    (claim61_matchingSet (n₁ := n₁) htn i).card =
      2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1)) := by
  classical
  have hab : claim64_pairCoordinate htn i (0 : Fin 2) ≠
      claim64_pairCoordinate htn i (1 : Fin 2) := by
    intro h
    have hv := congrArg Fin.val h
    simp [claim64_pairCoordinate] at hv
  have hfilter :
      claim61_matchingSet (n₁ := n₁) htn i =
        (Finset.univ : Finset (BooleanCube n₁)) ×ˢ
          ((Finset.univ : Finset (Slice (2 * n₀) n₀)).filter
            (fun T =>
              ¬ (claim64_pairCoordinate htn i 0 ∈ T.val ↔
                claim64_pairCoordinate htn i 1 ∈ T.val))) := by
    ext z
    simp [claim61_matchingSet]
  rw [hfilter, Finset.card_product, claim61_slice_mismatch_card hab]
  simp [BooleanCube]

lemma claim61_slice_card {N r : ℕ} :
    Fintype.card (Slice N r) = N.choose r := by
  have h := claim64_slice_filter_val_card
    (N := N) (r := r) (Q := fun _ : Finset (Fin N) => True)
  simp [card_blocks]

lemma claim61_matching_domain_card {n₁ n₀ : ℕ} :
    Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) =
      2 ^ n₁ * (2 * n₀).choose n₀ := by
  rw [Fintype.card_prod, claim61_slice_card]
  simp [BooleanCube]

lemma claim61_matchingSet_card_ratio
    {n₁ n₀ t : ℕ} (hn : 1 ≤ n₀) (htn : t ≤ n₀) (i : Fin t) :
    ((claim61_matchingSet (n₁ := n₁) htn i).card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) =
      (n₀ : ℝ) / (2 * n₀ - 1) := by
  rw [claim61_matchingSet_card htn i, claim61_matching_domain_card]
  have hid := congrArg (fun z : ℕ => (z : ℝ))
    (claim61_matching_choose_identity hn)
  norm_num at hid ⊢
  have hcast1 : ((2 * n₀ - 1 : ℕ) : ℝ) = 2 * n₀ - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast1] at hid
  have hchooseNat : 0 < (2 * n₀).choose n₀ :=
    Nat.choose_pos (by omega)
  have hchoose : (0 : ℝ) < ((2 * n₀).choose n₀ : ℝ) := by
    exact_mod_cast hchooseNat
  have hnR : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * n₀ - 1 := by
    nlinarith
  have hpow : (0 : ℝ) < 2 ^ n₁ := by positivity
  have hdomainR : 2 ^ n₁ * ((2 * n₀).choose n₀ : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hpow) (ne_of_gt hchoose)
  apply (div_eq_div_iff hdomainR (ne_of_gt hden)).2
  have hid' :
      (2 * ((2 * n₀ - 2).choose (n₀ - 1) : ℝ)) *
          (2 * n₀ - 1) =
        n₀ * ((2 * n₀).choose n₀ : ℝ) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hid
  calc
    (2 ^ n₁ * (2 * ((2 * n₀ - 2).choose (n₀ - 1) : ℝ))) *
        (2 * n₀ - 1) =
        2 ^ n₁ *
          ((2 * ((2 * n₀ - 2).choose (n₀ - 1) : ℝ)) * (2 * n₀ - 1)) := by
      ring
    _ = 2 ^ n₁ * (n₀ * ((2 * n₀).choose n₀ : ℝ)) := by rw [hid']
    _ = n₀ * (2 ^ n₁ * ((2 * n₀).choose n₀ : ℝ)) := by ring

lemma claim61_matchingSetUnion_subset_error_inter_biUnion
    {n₁ n₀ t : ℕ} (htn : t ≤ n₀)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)) :
    E ∩ claim61_matchingSetUnion (n₁ := n₁) htn ⊆
      (Finset.univ : Finset (Fin t)).biUnion
        (fun i => E ∩ claim61_matchingSet (n₁ := n₁) htn i) := by
  intro z hz
  rcases Finset.mem_inter.mp hz with ⟨hzE, hzU⟩
  rcases Finset.mem_biUnion.mp hzU with ⟨i, hi, hzSi⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨i, hi, Finset.mem_inter.mpr ⟨hzE, hzSi⟩⟩

lemma claim61_matching_error_inter_union_card_le
    {n₁ n₀ t : ℕ} (htn : t ≤ n₀)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀))
    (δ : ℝ)
    (hlocal : ∀ i : Fin t,
      ((E ∩ claim61_matchingSet (n₁ := n₁) htn i).card : ℝ) ≤
        δ * (claim61_matchingSet (n₁ := n₁) htn i).card) :
    ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn).card : ℝ) ≤
      δ * ∑ i : Fin t,
        (claim61_matchingSet (n₁ := n₁) htn i).card := by
  have hcard :
      (E ∩ claim61_matchingSetUnion (n₁ := n₁) htn).card ≤
        ∑ i : Fin t,
          (E ∩ claim61_matchingSet (n₁ := n₁) htn i).card := by
    calc
      _ ≤ ((Finset.univ : Finset (Fin t)).biUnion
          (fun i => E ∩ claim61_matchingSet (n₁ := n₁) htn i)).card :=
        Finset.card_le_card
          (claim61_matchingSetUnion_subset_error_inter_biUnion htn E)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin t)),
          (E ∩ claim61_matchingSet (n₁ := n₁) htn i).card :=
        Finset.card_biUnion_le
      _ = ∑ i : Fin t,
          (E ∩ claim61_matchingSet (n₁ := n₁) htn i).card := by
        simp
  have hcardR :
      ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn).card : ℝ) ≤
        ∑ i : Fin t,
          ((E ∩ claim61_matchingSet (n₁ := n₁) htn i).card : ℝ) := by
    exact_mod_cast hcard
  calc
    ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn).card : ℝ) ≤
        ∑ i : Fin t,
          ((E ∩ claim61_matchingSet (n₁ := n₁) htn i).card : ℝ) := hcardR
    _ ≤ ∑ i : Fin t,
        δ * (claim61_matchingSet (n₁ := n₁) htn i).card := by
      exact Finset.sum_le_sum (fun i _ => hlocal i)
    _ = δ * ∑ i : Fin t,
        ((claim61_matchingSet (n₁ := n₁) htn i).card : ℝ) := by
      rw [Finset.mul_sum]
    _ = δ * ((∑ i : Fin t,
        (claim61_matchingSet (n₁ := n₁) htn i).card : ℕ) : ℝ) := by
      congr 1
      simp

lemma claim61_matching_error_inter_union_density_le
    {n₁ n₀ t : ℕ} (hn : 1 ≤ n₀) (htpos : 1 ≤ t)
    (htn : t ≤ n₀)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)) (δ : ℝ)
    (hlocal : ∀ i : Fin t,
      ((E ∩ claim61_matchingSet (n₁ := n₁) htn i).card : ℝ) ≤
        δ * (claim61_matchingSet (n₁ := n₁) htn i).card) :
    ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn).card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
      δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) := by
  have hglobal := claim61_matching_error_inter_union_card_le htn E δ hlocal
  have hsumNat :
      ∑ i : Fin t, (claim61_matchingSet (n₁ := n₁) htn i).card =
        t * (2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1))) := by
    simp [claim61_matchingSet_card]
  have hDNat :
      0 < Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) := by
    rw [claim61_matching_domain_card]
    exact Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.choose_pos (by omega))
  have hDpos :
      (0 : ℝ) <
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by
    exact_mod_cast hDNat
  have hi : Fin t := ⟨0, by omega⟩
  have hratio := claim61_matchingSet_card_ratio (n₁ := n₁) hn htn hi
  rw [claim61_matchingSet_card htn hi] at hratio
  have hAeq :
      (((2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1))) : ℕ) : ℝ) =
        (n₀ : ℝ) / (2 * n₀ - 1) *
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) :=
    (div_eq_iff (ne_of_gt hDpos)).mp hratio
  apply (div_le_iff₀ hDpos).2
  calc
    ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn).card : ℝ) ≤
        δ * ((∑ i : Fin t,
          (claim61_matchingSet (n₁ := n₁) htn i).card : ℕ) : ℝ) := hglobal
    _ = δ *
        (((t * (2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1)))) : ℕ) : ℝ) := by
      rw [hsumNat]
    _ = (δ * (t : ℝ)) *
        (((2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1))) : ℕ) : ℝ) := by
      norm_num
      ring
    _ = (δ * (t : ℝ)) *
        ((n₀ : ℝ) / (2 * n₀ - 1) *
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ)) := by
      rw [hAeq]
    _ = (δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1))) *
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by ring

/-- Matching-case error bound for TR26-152 Lemma 6.1. Let `1 ≤ t ≤ n₀/4`. If
`|E ∩ S_i| ≤ δ·|S_i|` for every matching edge `i`, then
`|E|/|D| ≤ 1/2^(t-1) + δ·t·n₀/(2n₀-1)`.

The sets `S_i` overlap, so their local bounds are summed; this gives the factor
`t·n₀/(2n₀-1)`, which the paper's printed bound omits (`ERRATA.md`, E221). -/
theorem claim61_matching_globalError_density_le
    {n₁ n₀ t : ℕ} (htpos : 1 ≤ t) (htn : t ≤ n₀ / 4)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)) (δ : ℝ)
    (hlocal : ∀ i : Fin t,
      ((E ∩ claim61_matchingSet (n₁ := n₁) (by omega : t ≤ n₀) i).card : ℝ) ≤
        δ * (claim61_matchingSet (n₁ := n₁) (by omega : t ≤ n₀) i).card) :
    (E.card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
      1 / (2 : ℝ) ^ (t - 1) +
        δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) := by
  classical
  have hn : 1 ≤ n₀ := by omega
  have htn' : t ≤ n₀ := by omega
  let matchingComplement : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
    Finset.univ.filter (fun z =>
      ∀ i : Fin t,
        claim64_pairCoordinate htn' i 0 ∈ z.2.val ↔
          claim64_pairCoordinate htn' i 1 ∈ z.2.val)
  have hcover : E ⊆ matchingComplement ∪
      (E ∩ claim61_matchingSetUnion (n₁ := n₁) htn') := by
    intro z hzE
    by_cases hzU : z ∈ claim61_matchingSetUnion (n₁ := n₁) htn'
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzE, hzU⟩)
    · apply Finset.mem_union_left
      simp only [matchingComplement, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hi : z ∉ claim61_matchingSet (n₁ := n₁) htn' i := by
        intro hzi
        exact hzU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hzi⟩)
      simpa [claim61_matchingSet] using hi
  have hcard : E.card ≤ matchingComplement.card +
      (E ∩ claim61_matchingSetUnion (n₁ := n₁) htn').card := by
    calc
      E.card ≤ (matchingComplement ∪
          (E ∩ claim61_matchingSetUnion (n₁ := n₁) htn')).card :=
        Finset.card_le_card hcover
      _ ≤ matchingComplement.card +
          (E ∩ claim61_matchingSetUnion (n₁ := n₁) htn').card :=
        Finset.card_union_le _ _
  have hcardR : (E.card : ℝ) ≤ (matchingComplement.card : ℝ) +
      ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn').card : ℝ) := by
    exact_mod_cast hcard
  have hden : (0 : ℝ) <
      (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by
    rw [claim61_matching_domain_card]
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.choose_pos (by omega))
  have hcomplement :
      (matchingComplement.card : ℝ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
        1 / (2 : ℝ) ^ (t - 1) := by
    have hevent :
        (matchingComplement.card : ℝ) /
            (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) =
          Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
            ∀ i : Fin t,
              claim64_pairCoordinate htn' i 0 ∈ z.2.val ↔
                claim64_pairCoordinate htn' i 1 ∈ z.2.val) := by
      simpa [matchingComplement] using
        (claim64_eventProb_card
          (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
            ∀ i : Fin t,
              claim64_pairCoordinate htn' i 0 ∈ z.2.val ↔
                claim64_pairCoordinate htn' i 1 ∈ z.2.val)).symm
    rw [hevent, Probability.eventProb_prod_eq_avg_right]
    simpa [Probability.avg] using claim64_matching_eventProb_le htpos htn
  have hunion := claim61_matching_error_inter_union_density_le
    hn htpos htn' E δ hlocal
  calc
    (E.card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
        ((matchingComplement.card : ℝ) +
          ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn').card : ℝ)) /
            (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) :=
      div_le_div_of_nonneg_right hcardR hden.le
    _ = (matchingComplement.card : ℝ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) +
        ((E ∩ claim61_matchingSetUnion (n₁ := n₁) htn').card : ℝ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by ring
    _ ≤ 1 / (2 : ℝ) ^ (t - 1) +
        δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) :=
      add_le_add hcomplement hunion

end

end Slice.LowDegreeTest
