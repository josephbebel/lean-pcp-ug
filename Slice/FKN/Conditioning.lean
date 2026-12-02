import Probability.Average.Lemmas
import Slice.Basic

/-!
# Exact slice conditioning for Filmus's FKN theorem

The large-error argument after Lemma 4.12 of Filmus, *Friedgut–Kalai–Naor theorem for slices of
the Boolean cube*, conditions a uniformly random `k`-subset `T` of `Fin n` on its exact
intersection `T ∩ B = W` with a set `B` (the smaller of two coefficient clusters). This file
defines these fibres, counts them, proves that for `S` disjoint from `B` the count `|T ∩ S|` on a
fibre has the hypergeometric law of a `(k - |W|)`-subset of the `n - |B|` points outside `B`,
and proves the law of total expectation over `W ⊆ B`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

/-- The `k`-subsets `T` of `Fin n` with `T ∩ B = W`. -/
def sliceFixedIntersectionFiber {n k : ℕ} (B W : Finset (Fin n)) :
    Finset (Slice n k) :=
  Finset.univ.filter (fun T => T.val ∩ B = W)

/-- For `W ⊆ B` and `|W| ≤ k`, the fibre `T ∩ B = W` has `C(n - |B|, k - |W|)` elements: a
member is determined by its `k - |W|` points outside `B`. -/
theorem card_sliceFixedIntersectionFiber {n k : ℕ} (B W : Finset (Fin n))
    (hWB : W ⊆ B) (hWk : W.card ≤ k) :
    (sliceFixedIntersectionFiber (k := k) B W).card =
      Nat.choose (n - B.card) (k - W.card) := by
  classical
  let outside := (Finset.univ : Finset (Fin n)) \ B
  let choices := outside.powersetCard (k - W.card)
  have houtsideCard : outside.card = n - B.card := by
    simp [outside, Finset.card_sdiff_of_subset (Finset.subset_univ B)]
  have hcard : (sliceFixedIntersectionFiber (k := k) B W).card = choices.card := by
    refine Finset.card_bij (t := choices) (i := fun T _ => T.val \ B) ?_ ?_ ?_
    · intro T hT
      have hTW : T.val ∩ B = W := (Finset.mem_filter.mp hT).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · have hsplit := Finset.card_inter_add_card_sdiff T.val B
        rw [hTW, T.property] at hsplit
        omega
    · intro T₁ hT₁ T₂ hT₂ heq
      apply Subtype.ext
      have h₁ : T₁.val ∩ B = W := (Finset.mem_filter.mp hT₁).2
      have h₂ : T₂.val ∩ B = W := (Finset.mem_filter.mp hT₂).2
      calc
        T₁.val = (T₁.val \ B) ∪ (T₁.val ∩ B) := by
          simpa using (Finset.sdiff_union_inter T₁.val B).symm
        _ = (T₂.val \ B) ∪ (T₂.val ∩ B) := by rw [heq, h₁, h₂]
        _ = T₂.val := by simpa using Finset.sdiff_union_inter T₂.val B
    · intro V hV
      have hV' := Finset.mem_powersetCard.mp hV
      have hVoutside : V ⊆ outside := hV'.1
      have hVcard : V.card = k - W.card := hV'.2
      have hVW : Disjoint V W := by
        rw [Finset.disjoint_left]
        intro x hxV hxW
        have hxOutside := Finset.mem_sdiff.mp (hVoutside hxV)
        exact hxOutside.2 (hWB hxW)
      have hVWcard : (V ∪ W).card = k := by
        rw [Finset.card_union_of_disjoint hVW, hVcard]
        omega
      let T : Slice n k := ⟨V ∪ W, hVWcard⟩
      have hinter : T.val ∩ B = W := by
        ext x
        constructor
        · intro hx
          have hxUnion := (Finset.mem_inter.mp hx).1
          have hxB := (Finset.mem_inter.mp hx).2
          rcases Finset.mem_union.mp hxUnion with hxV | hxW
          · exact False.elim ((Finset.mem_sdiff.mp (hVoutside hxV)).2 hxB)
          · exact hxW
        · intro hxW
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_right V hxW, hWB hxW⟩
      refine ⟨T, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, hinter⟩
      · dsimp [T]
        ext x
        constructor
        · intro hx
          have hxUnion := (Finset.mem_sdiff.mp hx).1
          rcases Finset.mem_union.mp hxUnion with hxV | hxW
          · exact hxV
          · exact False.elim ((Finset.mem_sdiff.mp hx).2 (hWB hxW))
        · intro hxV
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left W hxV,
            (Finset.mem_sdiff.mp (hVoutside hxV)).2⟩
  rw [hcard, Finset.card_powersetCard, houtsideCard]

/-- For `W ⊆ B`, `S` disjoint from `B` and `|W| + s ≤ k`, the number of `T` in the fibre
`T ∩ B = W` with `|T ∩ S| = s` is `C(|S|, s) · C(n - |B| - |S|, k - |W| - s)`. -/
theorem card_filter_sliceFixedIntersectionFiber_inter_eq_choose_mul_choose
    {n k s : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B)
    (hBS : Disjoint B S) (hWsk : W.card + s ≤ k) :
    ((sliceFixedIntersectionFiber (k := k) B W).filter
      (fun T => (T.val ∩ S).card = s)).card =
        Nat.choose S.card s *
          Nat.choose (n - B.card - S.card) (k - W.card - s) := by
  classical
  let outside := (Finset.univ : Finset (Fin n)) \ (B ∪ S)
  let insideChoices := S.powersetCard s
  let outsideChoices := outside.powersetCard (k - W.card - s)
  have hunionCard : (B ∪ S).card = B.card + S.card := by
    rw [Finset.card_union_of_disjoint hBS]
  have houtsideCard : outside.card = n - B.card - S.card := by
    have hsubset : B ∪ S ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    have hcard := Finset.card_sdiff_of_subset hsubset
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    rw [hcard, hunionCard]
    omega
  have hcard :
      ((sliceFixedIntersectionFiber (k := k) B W).filter
        (fun T => (T.val ∩ S).card = s)).card =
          (insideChoices.product outsideChoices).card := by
    refine Finset.card_bij (t := insideChoices.product outsideChoices)
      (i := fun T _ => (T.val ∩ S, T.val \ (B ∪ S))) ?_ ?_ ?_
    · intro T hT
      have hTFiber := (Finset.mem_filter.mp hT).1
      have hTB : T.val ∩ B = W := (Finset.mem_filter.mp hTFiber).2
      have hTS : (T.val ∩ S).card = s := (Finset.mem_filter.mp hT).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨
        Finset.inter_subset_right, hTS⟩, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · have hinsideDisjoint : Disjoint (T.val ∩ B) (T.val ∩ S) :=
          hBS.mono Finset.inter_subset_right Finset.inter_subset_right
        have hinsideCard : (T.val ∩ (B ∪ S)).card = W.card + s := by
          rw [Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint hinsideDisjoint, hTB, hTS]
        have hsplit := Finset.card_inter_add_card_sdiff T.val (B ∪ S)
        rw [hinsideCard, T.property] at hsplit
        have hremaining : (T.val \ (B ∪ S)).card = k - (W.card + s) :=
          Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using hsplit)
        rw [hremaining]
        omega
    · intro T₁ hT₁ T₂ hT₂ heq
      apply Subtype.ext
      have hB₁ : T₁.val ∩ B = W :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2
      have hB₂ : T₂.val ∩ B = W :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).2
      have hS : T₁.val ∩ S = T₂.val ∩ S := by
        exact congrArg Prod.fst heq
      have houtside : T₁.val \ (B ∪ S) = T₂.val \ (B ∪ S) := by
        exact congrArg Prod.snd heq
      calc
        T₁.val = (T₁.val \ (B ∪ S)) ∪ (T₁.val ∩ (B ∪ S)) := by
          simpa using (Finset.sdiff_union_inter T₁.val (B ∪ S)).symm
        _ = (T₁.val \ (B ∪ S)) ∪
            ((T₁.val ∩ B) ∪ (T₁.val ∩ S)) := by
          rw [Finset.inter_union_distrib_left]
        _ = (T₂.val \ (B ∪ S)) ∪
            ((T₂.val ∩ B) ∪ (T₂.val ∩ S)) := by
          rw [houtside, hB₁, hB₂, hS]
        _ = (T₂.val \ (B ∪ S)) ∪ (T₂.val ∩ (B ∪ S)) := by
          rw [Finset.inter_union_distrib_left]
        _ = T₂.val := by simpa using Finset.sdiff_union_inter T₂.val (B ∪ S)
    · rintro ⟨A, C⟩ hAC
      have hA := Finset.mem_powersetCard.mp (Finset.mem_product.mp hAC).1
      have hC := Finset.mem_powersetCard.mp (Finset.mem_product.mp hAC).2
      have hWA : Disjoint W A := by
        refine Finset.disjoint_left.mpr ?_
        intro x hxW hxA
        exact (Finset.disjoint_left.mp hBS (hWB hxW) (hA.1 hxA))
      have hWAC : Disjoint (W ∪ A) C := by
        refine Finset.disjoint_left.mpr ?_
        intro x hxWA hxC
        have hxOutside := Finset.mem_sdiff.mp (hC.1 hxC)
        rcases Finset.mem_union.mp hxWA with hxW | hxA
        · exact hxOutside.2 (Finset.mem_union_left S (hWB hxW))
        · exact hxOutside.2 (Finset.mem_union_right B (hA.1 hxA))
      have hcardT : ((W ∪ A) ∪ C).card = k := by
        rw [Finset.card_union_of_disjoint hWAC,
          Finset.card_union_of_disjoint hWA, hA.2, hC.2]
        omega
      let T : Slice n k := ⟨(W ∪ A) ∪ C, hcardT⟩
      have hTB : T.val ∩ B = W := by
        ext x
        constructor
        · intro hx
          have hxB := (Finset.mem_inter.mp hx).2
          rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).1 with hxWA | hxC
          · rcases Finset.mem_union.mp hxWA with hxW | hxA
            · exact hxW
            · exact False.elim (Finset.disjoint_left.mp hBS hxB (hA.1 hxA))
          · exact False.elim ((Finset.mem_sdiff.mp (hC.1 hxC)).2
              (Finset.mem_union_left S hxB))
        · intro hxW
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left C
            (Finset.mem_union_left A hxW), hWB hxW⟩
      have hTS : T.val ∩ S = A := by
        ext x
        constructor
        · intro hx
          have hxS := (Finset.mem_inter.mp hx).2
          rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).1 with hxWA | hxC
          · rcases Finset.mem_union.mp hxWA with hxW | hxA
            · exact False.elim (Finset.disjoint_left.mp hBS (hWB hxW) hxS)
            · exact hxA
          · exact False.elim ((Finset.mem_sdiff.mp (hC.1 hxC)).2
              (Finset.mem_union_right B hxS))
        · intro hxA
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left C
            (Finset.mem_union_right W hxA), hA.1 hxA⟩
      have houtside : T.val \ (B ∪ S) = C := by
        ext x
        constructor
        · intro hx
          have hxNot := (Finset.mem_sdiff.mp hx).2
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with hxWA | hxC
          · rcases Finset.mem_union.mp hxWA with hxW | hxA
            · exact False.elim (hxNot (Finset.mem_union_left S (hWB hxW)))
            · exact False.elim (hxNot (Finset.mem_union_right B (hA.1 hxA)))
          · exact hxC
        · intro hxC
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right (W ∪ A) hxC,
            (Finset.mem_sdiff.mp (hC.1 hxC)).2⟩
      refine ⟨T, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ T, hTB⟩, by rw [hTS, hA.2]⟩
      · exact Prod.ext hTS houtside
  rw [hcard]
  simp [insideChoices, outsideChoices, Finset.card_powersetCard, houtsideCard]

/-- The conditional probability mass of `|T ∩ S| = s` on the exact fibre `T ∩ B = W`. -/
def fixedIntersectionHypergeomMass {n k : ℕ} (B W S : Finset (Fin n)) (s : ℕ) : ℝ :=
  Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W)
    (fun T => if (T.val ∩ S).card = s then 1 else 0)

/-- On the fibre `T ∩ B = W`, a disjoint intersection uses at most the remaining
`k - |W|` coordinates. -/
theorem inter_card_le_sub_on_sliceFixedIntersectionFiber
    {n k : ℕ} (B W S : Finset (Fin n)) (hBS : Disjoint B S)
    (T : Slice n k) (hT : T ∈ sliceFixedIntersectionFiber B W) :
    (T.val ∩ S).card ≤ k - W.card := by
  have hTB : T.val ∩ B = W := (Finset.mem_filter.mp hT).2
  have hdisjoint : Disjoint (T.val ∩ B) (T.val ∩ S) :=
    hBS.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunionSubset : (T.val ∩ B) ∪ (T.val ∩ S) ⊆ T.val := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxB | hxS
    · exact (Finset.mem_inter.mp hxB).1
    · exact (Finset.mem_inter.mp hxS).1
  have hcard := Finset.card_le_card hunionSubset
  rw [Finset.card_union_of_disjoint hdisjoint, hTB, T.property] at hcard
  omega

/-- Values above the remaining slice weight have zero conditional mass. -/
theorem fixedIntersectionHypergeomMass_eq_zero_of_remaining_lt
    {n k s : ℕ} (B W S : Finset (Fin n)) (hBS : Disjoint B S)
    (hs : k - W.card < s) :
    fixedIntersectionHypergeomMass (k := k) B W S s = 0 := by
  classical
  unfold fixedIntersectionHypergeomMass Probability.avgOn
  split_ifs with hfiber
  · rfl
  · have hsum :
        ∑ T ∈ sliceFixedIntersectionFiber (k := k) B W,
            (if (T.val ∩ S).card = s then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro T hT
      rw [ite_eq_right]
      intro heq
      have hle := inter_card_le_sub_on_sliceFixedIntersectionFiber B W S hBS T hT
      omega
    rw [hsum]
    simp

/-- The conditional law of `|T ∩ S|` on the fibre `T ∩ B = W` is hypergeometric on the
`n - |B|` points outside `B`: its mass at `s` is
`C(|S|, s) · C(n - |B| - |S|, k - |W| - s) / C(n - |B|, k - |W|)`. -/
theorem fixedIntersectionHypergeomMass_eq_choose_mul_choose
    {n k s : ℕ} (B W S : Finset (Fin n)) (hWB : W ⊆ B)
    (hBS : Disjoint B S) (hWsk : W.card + s ≤ k)
    (hremaining : k - W.card ≤ n - B.card) :
    fixedIntersectionHypergeomMass (k := k) B W S s =
      (Nat.choose S.card s : ℝ) *
          Nat.choose (n - B.card - S.card) (k - W.card - s) /
        Nat.choose (n - B.card) (k - W.card) := by
  classical
  have hWk : W.card ≤ k := by omega
  have hfiberCard := card_sliceFixedIntersectionFiber (k := k) B W hWB hWk
  have hchoosePos : 0 < Nat.choose (n - B.card) (k - W.card) :=
    Nat.choose_pos hremaining
  have hfiberNe : (sliceFixedIntersectionFiber (k := k) B W).card ≠ 0 := by
    rw [hfiberCard]
    exact hchoosePos.ne'
  have hsum :
      ∑ T ∈ sliceFixedIntersectionFiber (k := k) B W,
          (if (T.val ∩ S).card = s then (1 : ℝ) else 0) =
        (((sliceFixedIntersectionFiber (k := k) B W).filter
          (fun T => (T.val ∩ S).card = s)).card : ℝ) := by
    simp
  unfold fixedIntersectionHypergeomMass Probability.avgOn
  simp only [hfiberNe, ↓reduceDIte]
  rw [hsum,
    card_filter_sliceFixedIntersectionFiber_inter_eq_choose_mul_choose
      B W S hWB hBS hWsk,
    hfiberCard, Nat.cast_mul]

/-- A sum over the slice splits as a sum over `W ⊆ B` of sums over the fibres `T ∩ B = W`. -/
theorem sum_slice_eq_sum_fixedIntersectionFibers {n k : ℕ}
    (B : Finset (Fin n)) (g : Slice n k → ℝ) :
    ∑ T : Slice n k, g T =
      ∑ W ∈ B.powerset, ∑ T ∈ sliceFixedIntersectionFiber (k := k) B W, g T := by
  classical
  symm
  calc
    (∑ W ∈ B.powerset, ∑ T ∈ sliceFixedIntersectionFiber (k := k) B W, g T) =
        ∑ W ∈ B.powerset, ∑ T : Slice n k,
          if T.val ∩ B = W then g T else 0 := by
      simp only [sliceFixedIntersectionFiber, Finset.sum_filter]
    _ = ∑ T : Slice n k, ∑ W ∈ B.powerset,
          if T.val ∩ B = W then g T else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ T : Slice n k, g T := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_eq_single (T.val ∩ B)]
      · simp
      · intro W hW hne
        simp only [hne.symm, ↓reduceIte]
      · simp [Finset.inter_subset_right]

/-- The law of total expectation over the assignments `W = T ∩ B`: the slice average of `g` is
the sum over `W ⊆ B` of the fibre probability times the fibre average. -/
theorem avg_eq_sum_weighted_avgOn_fixedIntersectionFibers
    {n k : ℕ} (B : Finset (Fin n)) (g : Slice n k → ℝ) :
    Probability.avg g = ∑ W ∈ B.powerset,
      ((sliceFixedIntersectionFiber (k := k) B W).card : ℝ) /
          Nat.choose n k *
        Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) g := by
  classical
  have hcardMulAvgOn (s : Finset (Slice n k)) :
      (s.card : ℝ) * Probability.avgOn s g = ∑ T ∈ s, g T := by
    unfold Probability.avgOn
    by_cases hs : s.card = 0
    · have hsEmpty : s = ∅ := Finset.card_eq_zero.mp hs
      simp [hsEmpty]
    · simp only [hs, ↓reduceDIte]
      have hsR : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
      field_simp [hsR]
  unfold Probability.avg
  rw [sum_slice_eq_sum_fixedIntersectionFibers B g]
  rw [Slice.card, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro W _
  rw [← hcardMulAvgOn (sliceFixedIntersectionFiber (k := k) B W)]
  ring

end Slice.FKN
