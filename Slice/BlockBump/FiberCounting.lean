import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Slice.Profile.Identity
import Slice.BlockBump.BlockAverage
import Slice.Probability
import Slice.Card
import Slice.BlockBump.Defs
open Finset

/-!
# Block bump argument: fiber counting

Two counting identities for fiber sums over a family `U` of `r`-slices, where a fiber base `F` is
an `(r-1)`-slice, its members are the slices `F ∪ {x}` (`fiberMember`), and `T = fiberCount F`
counts the members in `U`. With `A_m = block n m = {0, …, m-1}`:

* `fiber_weighted_sum`: for left-compressed `U`,
  `∑_{x ∉ F} 1_U(F ∪ {x}) · (|F ∩ A_m| + 1_{x ∈ A_m}) = |F ∩ A_m| · T + min(T, |A_m \ F|)`;
* `pair_decompose_coord_count`: for every coordinate `i`,
  `r · |{S ∈ U : i ∈ S}| = ∑_F ([i ∈ F] · T(F) + [i ∉ F] · 1_U(F ∪ {i}))`.

The pair decomposition is used for the block-average identity in
`Slice.BlockBump.FiberIdentity`. Part of the block-bump argument (see `Slice.BlockBump`).
-/

namespace Slice
section

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-! ### Per-fiber evaluation and pair decomposition -/


/--
Per-fiber sum. For left-compressed `U`, a fiber base `F` and `A_m = block n m`, the sum over
`x ∉ F` of `1_U(F ∪ {x}) · (|F ∩ A_m| + 1_{x ∈ A_m})` equals `|F ∩ A_m| · T + min(T, |A_m \ F|)`,
where `T = fiberCount F`.

Among `x ∈ A_m \ F`, exactly `min(T, |A_m \ F|)` extend `F` to a set in `U`, because by
left-compression the accepting coordinates are the `T` smallest coordinates outside `F`.
-/
lemma _root_.Slice.UniqueTester.fiber_weighted_sum
    (hr : 0 < r)
    (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (F : Slice n (r - 1))
    (m : ℕ) (hm : m ≤ n) :
    let A_m := block n m hm
    let T := fiberCount hr U F
    let K_cap_A := (F.val ∩ A_m).card
    let A_minus_K := (A_m \ F.val).card
    (∑ x : Fin n, if hx : x ∉ F.val then
      (indicator U (fiberMember hr F x hx)) * ((K_cap_A : ℝ) + (if x ∈ A_m then 1 else 0))
    else 0) = (K_cap_A : ℝ) * T + min T A_minus_K := by
  classical
  intro A_m T K_cap_A A_minus_K

  -- Split the sum into two parts: the constant K_cap_A part and the indicator part
  have h_split : (∑ x : Fin n, if hx : x ∉ F.val then
      (indicator U (fiberMember hr F x hx)) * ((K_cap_A : ℝ) + (if x ∈ A_m then 1 else 0))
    else 0) =
      (∑ x : Fin n, if hx : x ∉ F.val then
        (indicator U (fiberMember hr F x hx)) * (K_cap_A : ℝ)
      else 0) +
      (∑ x : Fin n, if hx : x ∉ F.val then
        (indicator U (fiberMember hr F x hx)) * (if x ∈ A_m then 1 else 0)
      else 0) := by
    rw [← Finset.sum_add_distrib]
    congr; ext x
    by_cases hx : x ∉ F.val <;> simp [hx]
    split_ifs <;> ring

  rw [h_split]

  -- First term: `|F ∩ A_m| · T`
  have h_first : (∑ x : Fin n, if hx : x ∉ F.val then
      (indicator U (fiberMember hr F x hx)) * (K_cap_A : ℝ)
    else 0) = (K_cap_A : ℝ) * T := by
    symm
    calc (K_cap_A : ℝ) * T
        = (K_cap_A : ℝ) * (∑ x : Fin n, if hx : x ∉ F.val then indicator U (fiberMember hr F x hx) else 0) := by
            congr 1
            unfold T fiberCount indicator
            classical
            -- Convert the sum to a sum over the subtype `{x // x ∉ F}`
            have h_to_subtype : (∑ x : Fin n, if hx : x ∉ F.val then
                  (if fiberMember hr F x hx ∈ U then (1 : ℝ) else 0) else 0) =
                ∑ hx : {x : Fin n // x ∉ F.val}, (if fiberMember hr F hx.1 hx.2 ∈ U then (1 : ℝ) else 0) := by
              -- `Finset.sum_bij_ne_zero` along the inclusion of the subtype
              let s : Finset {x : Fin n // x ∉ F.val} := Finset.univ
              let t : Finset (Fin n) := Finset.univ
              let f := fun hx : {x : Fin n // x ∉ F.val} =>
                if fiberMember hr F hx.1 hx.2 ∈ U then (1 : ℝ) else 0
              let hfun := fun x : Fin n =>
                if hx : x ∉ F.val then (if fiberMember hr F x hx ∈ U then (1 : ℝ) else 0) else 0
              have hsum :=
                Finset.sum_bij_ne_zero
                  (s := s) (t := t) (f := f) (g := hfun)
                  (i := fun hx _ _ => hx.1)
                  (fun _ _ _ => by simp [t])
                  (fun hx₁ _ _ hx₂ _ _ h => Subtype.ext (by simpa using h))
                  (by
                    intro x _ hx_ne
                    by_cases hx : x ∉ F.val
                    · use ⟨x, hx⟩
                      simp only [s, Finset.mem_univ]
                      constructor
                      · simp [f, hfun, hx] at hx_ne ⊢
                        exact hx_ne
                      constructor
                    · simp [hfun, hx] at hx_ne)
                  (by
                    intro hx _ _
                    simp [f, hfun, hx.property])
              simpa [s, t, f, hfun] using hsum.symm

            -- `fiberCount` as a sum of indicators
            show (fiberCount hr U F : ℝ) = ∑ x : Fin n, if hx : x ∉ F.val then
                (if fiberMember hr F x hx ∈ U then (1 : ℝ) else 0) else 0
            simp only [fiberCount]
            classical
            have h_card : (((fiberChoices F).attach.filter fun x =>
                    fiberMember hr F x.1 (mem_fiberChoices.1 x.2) ∈ U).card : ℝ) =
                  ∑ x ∈ (fiberChoices F).attach,
                    if fiberMember hr F x.1 (mem_fiberChoices.1 x.2) ∈ U then (1 : ℝ) else 0 := by
              simp only [Finset.sum_boole]
            rw [h_card]
            -- The sum over `(fiberChoices F).attach` is the sum over the subtype `{x // x ∉ F}`

            have h_attach_to_fintype :
                (∑ x ∈ (fiberChoices F).attach,
                  if fiberMember hr F x.1 (mem_fiberChoices.1 x.2) ∈ U then (1 : ℝ) else 0) =
                ∑ x : {y // y ∈ fiberChoices F},
                  if fiberMember hr F x.1 (mem_fiberChoices.1 x.2) ∈ U then (1 : ℝ) else 0 := by
              rfl
            rw [h_attach_to_fintype]

            trans (∑ hx : {x : Fin n // x ∉ F.val},
                if fiberMember hr F hx.1 hx.2 ∈ U then (1 : ℝ) else 0)
            · refine Fintype.sum_equiv ?_ _ _ ?_
              · exact Equiv.subtypeEquiv (Equiv.refl (Fin n)) (fun x => by simp [fiberChoices])
              · intro ⟨x, hx⟩
                simp
                congr 1

            exact h_to_subtype.symm
      _ = ∑ x : Fin n, (K_cap_A : ℝ) * (if hx : x ∉ F.val then indicator U (fiberMember hr F x hx) else 0) := by
            rw [Finset.mul_sum]
      _ = ∑ x : Fin n, if hx : x ∉ F.val then (indicator U (fiberMember hr F x hx)) * (K_cap_A : ℝ) else 0 := by
            congr 1
            ext x
            by_cases hx : x ∉ F.val <;> simp [hx]; ring

  -- Second term: `min(T, |A_m \ F|)`
  have h_second : (∑ x : Fin n, if hx : x ∉ F.val then
      (indicator U (fiberMember hr F x hx)) * (if x ∈ A_m then 1 else 0)
    else 0) = min T A_minus_K := by
    -- Among x ∈ A_m \ F, exactly min(T, |A_m \ F|) satisfy indicator(F ∪ {x}) = 1
    -- This uses left-compression: accepting coordinates form an initial segment

    -- only `x` with `x ∉ F` and `x ∈ A_m` contribute
    have h_eq : (∑ x : Fin n, if hx : x ∉ F.val then
        (indicator U (fiberMember hr F x hx)) * (if x ∈ A_m then 1 else 0)
      else 0) =
        ∑ x : Fin n, if x ∉ F.val ∧ x ∈ A_m then
          (if hx : x ∉ F.val then indicator U (fiberMember hr F x hx) else 0)
        else 0 := by
      congr 1
      ext x
      by_cases hx : x ∉ F.val
      · by_cases hxm : x ∈ A_m
        · simp [hx, hxm]
        · simp [hx, hxm]
      · simp [hx]

    rw [h_eq]


    have h_as_card : (∑ x : Fin n, if x ∉ F.val ∧ x ∈ A_m then
          (if hx : x ∉ F.val then indicator U (fiberMember hr F x hx) else 0)
        else 0) =
        ((Finset.univ.filter (fun x => x ∉ F.val ∧ x ∈ A_m ∧
          (if hx : x ∉ F.val then indicator U (fiberMember hr F x hx) = 1 else False))).card : ℝ) := by
      unfold indicator
      rw [← Finset.sum_boole]
      congr 1
      ext x
      simp
      by_cases hx : x ∉ F.val
      · by_cases hxm : x ∈ A_m
        · simp [hx, hxm]
        · simp [hx, hxm]
      · simp [hx]

    rw [h_as_card]

    -- By left-compression, `F ∪ {x} ∈ U` iff `fiberRank F x < T`
    -- (`leftCompressed_threshold_characterization`)
    -- So we count: |{x : x ∉ F ∧ x ∈ A_m ∧ rank_F(x) < T}|


    have h_filter_eq : Finset.univ.filter (fun x => x ∉ F.val ∧ x ∈ A_m ∧
          (if hx : x ∉ F.val then indicator U (fiberMember hr F x hx) = 1 else False)) =
        Finset.univ.filter (fun x => x ∉ F.val ∧ x ∈ A_m ∧
          fiberRank F x < fiberCount hr U F) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x ∉ F.val
      · by_cases hxm : x ∈ A_m
        · simp [hx, hxm]
          unfold indicator
          simp
          exact leftCompressed_threshold_characterization hr U hU_compressed F x hx
        · simp [hx, hxm]
      · simp [hx]

    rw [h_filter_eq]

    -- `A_m = {0, …, m-1}` is an initial segment, so `A_m \ F` and `{x ∉ F : rank x < T}` are both
    -- initial segments of the complement of `F`; their intersection has `min(T, |A_m \ F|)`
    -- elements



    let targetSet := Finset.univ.filter (fun x => x ∉ F.val ∧ x ∈ A_m ∧
          fiberRank F x < fiberCount hr U F)

    show (targetSet.card : ℝ) = min T A_minus_K

    -- Elements of `A_m` are exactly those with value `< m`
    have h_block_characterization : ∀ x : Fin n, x ∈ A_m ↔ x.val < m := by
      intro x
      unfold A_m block
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨i, hi⟩
        rw [← hi]
        simp
      · intro hx_lt_m
        use ⟨x.val, hx_lt_m⟩
        simp [Fin.castLE]

    -- If `x ∈ A_m` and `y ∉ A_m`, then `x < y`
    have h_block_lt : ∀ x y : Fin n, x ∈ A_m → y ∉ A_m → x < y := by
      intro x y hx_in hy_out
      rw [h_block_characterization] at hx_in hy_out
      push Not at hy_out
      calc x.val < m := hx_in
        _ ≤ y.val := hy_out

    -- If `x ∈ A_m \ F` and `y ∉ F`, `y ∉ A_m`, then `fiberRank F x < fiberRank F y`
    have h_rank_block_order : ∀ x y : Fin n, x ∈ A_m → x ∉ F.val → y ∉ F.val → y ∉ A_m →
        fiberRank F x < fiberRank F y := by
      intro x y hx_Am hx_F hy_F hy_Am
      unfold fiberRank
      -- `fiberRank F x = |{z ∉ F : z < x}|`, a proper subset of the corresponding set for `y`
      have hxy_lt : x < y := h_block_lt x y hx_Am hy_Am
      have h_subset : (Finset.univ.filter fun z => z ∉ F.val ∧ z < x) ⊂
          (Finset.univ.filter fun z => z ∉ F.val ∧ z < y) := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · -- Subset
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          obtain ⟨hz_F, hz_x⟩ := hz
          exact ⟨hz_F, Fin.lt_trans hz_x hxy_lt⟩
        · -- Not equal
          intro h_eq
          -- x is in RHS but not in LHS
          have hx_rhs : x ∈ Finset.univ.filter fun z => z ∉ F.val ∧ z < y := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx_F, hxy_lt⟩
          have hx_not_lhs : x ∉ Finset.univ.filter fun z => z ∉ F.val ∧ z < x := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
            intro _
            exact Fin.le_refl x
          rw [h_eq] at hx_not_lhs
          exact hx_not_lhs hx_rhs
      exact Finset.card_lt_card h_subset

    by_cases h_case : T ≤ A_minus_K
    · -- Case 1: T ≤ |A_m \ F|, so min = T
      rw [Nat.min_eq_left h_case]

      -- Every `x ∉ F` with rank `< T` lies in `A_m`, since the first `|A_m \ F| ≥ T` elements
      -- outside `F` are in `A_m`

      have h_eq_sets : targetSet = Finset.univ.filter (fun x => x ∉ F.val ∧ fiberRank F x < T) := by
        unfold targetSet
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hx_F, _, hx_rank⟩
          exact ⟨hx_F, hx_rank⟩
        · intro ⟨hx_F, hx_rank⟩
          refine ⟨hx_F, ?_, hx_rank⟩
          -- If `x ∉ A_m`, every `y ∈ A_m \ F` has smaller rank, so `rank x ≥ |A_m \ F| ≥ T`
          by_contra hx_not_Am

          have h_all_smaller : ∀ y : Fin n, y ∈ A_m → y ∉ F.val → fiberRank F y < fiberRank F x := by
            intro y hy_Am hy_F
            exact h_rank_block_order y x hy_Am hy_F hx_F hx_not_Am

          -- So `|A_m \ F| ≤ fiberRank F x`
          have h_count : A_minus_K ≤ fiberRank F x := by
            unfold A_minus_K
            -- Show that (A_m \ F.val) can be injected into {z : z ∉ F ∧ z < x}
            calc (A_m \ F.val).card
                ≤ (Finset.univ.filter (fun y => y ∈ A_m ∧ y ∉ F.val ∧ fiberRank F y < fiberRank F x)).card := by
                  apply Finset.card_le_card
                  intro y hy
                  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                  exact ⟨hy.1, hy.2, h_all_smaller y hy.1 hy.2⟩
              _ ≤ fiberRank F x := by
                  unfold fiberRank
                  apply Finset.card_le_card
                  intro y hy
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                  obtain ⟨_, hy_F, hy_rank⟩ := hy
                  -- `fiberRank F y < fiberRank F x` forces `y < x`
                  by_contra hy_not_lt
                  push Not at hy_not_lt
                  have hy_ge_x : x ≤ y := hy_not_lt hy_F
                  cases' Fin.lt_or_eq_of_le hy_ge_x with hxy_lt hxy_eq
                  · -- Case x < y: then rank x < rank y (since x ∉ F), contradicting rank y < rank x
                    have hrank_mono : fiberRank F x < fiberRank F y := by
                      unfold fiberRank
                      apply Finset.card_lt_card
                      apply Finset.ssubset_iff_subset_ne.mpr
                      constructor
                      · intro z hz
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                        exact ⟨hz.1, Fin.lt_trans hz.2 hxy_lt⟩
                      · intro h_eq
                        have hx_in : x ∈ Finset.univ.filter (fun z => z ∉ F.val ∧ z < y) := by
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                          exact ⟨hx_F, hxy_lt⟩
                        have hx_not : x ∉ Finset.univ.filter (fun z => z ∉ F.val ∧ z < x) := by
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
                          intro _; exact Fin.le_refl x
                        rw [← h_eq] at hx_in
                        exact hx_not hx_in
                    have : fiberRank F y < fiberRank F x := hy_rank
                    linarith
                  · -- Case x = y: contradiction
                    subst hxy_eq
                    linarith

          have h_contra : fiberRank F x ≥ T := by
            calc fiberRank F x ≥ A_minus_K := h_count
              _ ≥ T := h_case
          linarith

      rw [h_eq_sets]
      -- `|{x ∉ F : rank x < T}| = T`: by left-compression these are the `x` with `F ∪ {x} ∈ U`
      have h_card_eq_T : (Finset.univ.filter (fun x => x ∉ F.val ∧ fiberRank F x < T)).card = T := by


        -- Set 1: {x : Fin n | x ∉ F ∧ rank x < threshold}
        -- Set 2: {y : fiberChoices F | fiberMember F y ∈ U}
        let set1 := Finset.univ.filter (fun x : Fin n => x ∉ F.val ∧ fiberRank F x < fiberCount hr U F)
        let set2 := (fiberChoices F).attach.filter (fun y => fiberMember hr F y.1 (mem_fiberChoices.mp y.2) ∈ U)

        show set1.card = set2.card

        -- Establish bijection from set2 to set1 via the map y ↦ y.1
        symm
        apply Finset.card_bij (s := set2) (t := set1) (fun (y : {x // x ∈ fiberChoices F}) _ => y.1)
        · -- Maps into set1
          intro y hy
          simp only [set2, Finset.mem_filter, Finset.mem_attach, true_and] at hy
          simp only [set1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hy_F : y.1 ∉ F.val := mem_fiberChoices.mp y.2
          constructor
          · exact hy_F
          · have := leftCompressed_threshold_characterization hr U hU_compressed F y.1 hy_F
            exact this.mp hy
        · -- Injective
          intro y1 _ y2 _ h_eq
          exact Subtype.ext h_eq
        · -- Surjective
          intro x hx
          simp only [set1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨hx_F, hx_rank⟩ := hx
          have hx_choices : x ∈ fiberChoices F := by
            simp [fiberChoices, Finset.mem_filter, hx_F]
          refine ⟨⟨x, hx_choices⟩, ?_, rfl⟩
          simp only [set2, Finset.mem_filter, Finset.mem_attach, true_and]
          have := leftCompressed_threshold_characterization hr U hU_compressed F x hx_F
          exact this.mpr hx_rank

      simp [h_card_eq_T]

    · -- Case 2: |A_m \ F| < T, so min = |A_m \ F|
      push Not at h_case
      rw [Nat.min_eq_right (Nat.le_of_lt h_case)]

      -- Every `x ∈ A_m \ F` has rank `< |A_m \ F| < T`

      have h_all_in_threshold : ∀ x : Fin n, x ∈ A_m → x ∉ F.val → fiberRank F x < T := by
        intro x hx_Am hx_F
        have h_rank_bound : fiberRank F x < A_minus_K := by
          unfold A_minus_K fiberRank
          -- Since `A_m` is an initial segment, `rank x = |{z ∈ A_m \ F : z < x}|`, a set that
          -- does not contain `x`

          have h_rank_eq : (Finset.univ.filter (fun z => z ∉ F.val ∧ z < x)) =
              (A_m \ F.val).filter (fun z => z < x) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            constructor
            · intro ⟨hz_F, hz_x⟩
              constructor
              · constructor
                · -- z ∈ A_m because z < x and x ∈ A_m
                  rw [h_block_characterization]
                  calc z.val < x.val := hz_x
                    _ < m := (h_block_characterization x).mp hx_Am
                · exact hz_F
              · exact hz_x
            · intro ⟨⟨_, hz_F⟩, hz_x⟩
              exact ⟨hz_F, hz_x⟩

          rw [h_rank_eq]
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · exact Finset.filter_subset _ _
          · intro h_eq
            -- x is in A_m \ F but not in the filtered set
            have hx_in_diff : x ∈ A_m \ F.val := by
              simp only [Finset.mem_sdiff]
              exact ⟨hx_Am, hx_F⟩
            have hx_not_in_filter : x ∉ (A_m \ F.val).filter (fun z => z < x) := by
              simp only [Finset.mem_filter, not_and, not_lt]
              intro _
              exact Fin.le_refl x
            rw [h_eq] at hx_not_in_filter
            exact hx_not_in_filter hx_in_diff

        calc fiberRank F x < A_minus_K := h_rank_bound
          _ < T := h_case

      have h_eq_sets : targetSet = A_m \ F.val := by
        unfold targetSet
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · intro ⟨hx_F, hx_Am, _⟩
          exact ⟨hx_Am, hx_F⟩
        · intro ⟨hx_Am, hx_F⟩
          exact ⟨hx_F, hx_Am, h_all_in_threshold x hx_Am hx_F⟩

      simp [h_eq_sets, A_minus_K]

  have h_final : (K_cap_A : ℝ) * T + min T A_minus_K =
      (K_cap_A : ℝ) * (T : ℝ) + (min T A_minus_K : ℝ) := by
    simp [Nat.cast_min]

  rw [h_first, h_second, h_final]

/--
**Pair decomposition with factor `r`.** For every coordinate `i`,
`r · |{S ∈ U : i ∈ S}| = ∑_F ([i ∈ F] · fiberCount F + [i ∉ F] · 1_U(F ∪ {i}))`, the sum over
all `(r-1)`-slices `F`.

Both sides count the pairs `(S, y)` with `S ∈ U`, `i ∈ S`, `y ∈ S`, grouped on the right by
`F = S \ {y}`: if `y ≠ i` then `i ∈ F` and `S` is one of the `fiberCount F` accepted members;
if `y = i` then `i ∉ F` and `S = F ∪ {i}`.
-/
lemma _root_.Slice.UniqueTester.pair_decompose_coord_count
    (hr : 0 < r) (U : Finset (Slice n r)) (i : Fin n) :
  (r : ℝ) * (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) =
  ∑ F : Slice n (r - 1),
      ((if i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
     + (if h : i ∉ F.val
        then (if fiberMember hr F i h ∈ U then 1 else 0) else 0)) := by
  classical
  -- Both sides count pairs `(S, y)` with `S ∈ U`, `i ∈ S`, `y ∈ S`

  have h_lhs : (r : ℝ) * (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) =
      ∑ S ∈ Finset.filter (fun S => i ∈ S.val) U, (Finset.card S.val : ℝ) := by
    conv_rhs =>
      arg 2
      ext S
      rw [show (Finset.card S.val : ℝ) = r from Nat.cast_injective.eq_iff.mpr S.property]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

  -- Group the pairs by `F = S \ {y}`: `i ∈ F` when `y ≠ i`, and `i ∉ F` when `y = i`

  have h_rhs : (∑ F : Slice n (r - 1),
      ((if i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
     + (if h : i ∉ F.val
        then (if fiberMember hr F i h ∈ U then 1 else 0) else 0))) =
    ∑ S ∈ Finset.filter (fun S => i ∈ S.val) U, (Finset.card S.val : ℝ) := by

    rw [Finset.sum_add_distrib]

    -- Part 1: the `fiberCount` terms count the pairs with `y ≠ i`, `r - 1` for each `S`
    have h_part1 : (∑ F : Slice n (r - 1), if i ∈ F.val then (fiberCount hr U F : ℝ) else 0) =
        (∑ S ∈ Finset.filter (fun S => i ∈ S.val) U, (Finset.card S.val - 1 : ℝ)) := by

      -- `fiberCount F = |{S ∈ U : F ⊆ S}|`
      have h_fiberCount_expand : ∀ F : Slice n (r - 1),
          (fiberCount hr U F : ℝ) = ∑ S ∈ U, if F.val ⊆ S.val then (1 : ℝ) else 0 := by
        intro F
        unfold fiberCount
        classical

        have h_rhs_card : (∑ S ∈ U, if F.val ⊆ S.val then (1 : ℝ) else 0) =
            (Finset.card (Finset.filter (fun S => F.val ⊆ S.val) U) : ℝ) := by
          simp [Finset.sum_boole]

        rw [h_rhs_card]
        congr 1


        apply Finset.card_bij
        · -- Forward map: x ↦ fiberMember F x
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_attach] at hx
          simp only [Finset.mem_filter]
          constructor
          · exact hx.2
          · intro y hy
            have hxmem : x.1 ∈ fiberChoices F := x.2
            have hx_notin : x.1 ∉ F.val := (mem_fiberChoices (F:=F) (x:=x.1)).1 hxmem
            unfold fiberMember
            simp only
            apply Finset.mem_insert_of_mem
            exact hy
        · -- Injectivity: if fiberMember F x₁ = fiberMember F x₂, then x₁ = x₂
          intro x₁ hx₁ x₂ hx₂ h_eq
          simp only [Finset.mem_filter, Finset.mem_attach] at hx₁ hx₂
          have hx₁mem : x₁.1 ∈ fiberChoices F := x₁.2
          have hx₁_notin : x₁.1 ∉ F.val := (mem_fiberChoices (F:=F) (x:=x₁.1)).1 hx₁mem
          have hx₂mem : x₂.1 ∈ fiberChoices F := x₂.2
          have hx₂_notin : x₂.1 ∉ F.val := (mem_fiberChoices (F:=F) (x:=x₂.1)).1 hx₂mem
          -- If insert x₁ F = insert x₂ F and x₁,x₂ ∉ F, then x₁ = x₂
          unfold fiberMember at h_eq
          simp only at h_eq
          have h_val_eq : insert x₁.1 F.val = insert x₂.1 F.val := by
            have := congr_arg (fun (s : Slice n r) => s.val) h_eq
            simp at this
            exact this
          have : x₁.1 ∈ insert x₂.1 F.val := by
            rw [← h_val_eq]
            simp
          rw [Finset.mem_insert] at this
          cases this with
          | inl h => exact Subtype.ext h
          | inr h => exact absurd h hx₁_notin
        · -- Surjectivity: for each S ∈ U with F ⊆ S, extract unique x ∈ S \ F
          intro S hS
          simp only [Finset.mem_filter] at hS
          -- Since |S| = r and |F| = r-1, we have |S \ F| = 1
          have h_card_diff : (S.val \ F.val).card = 1 := by
            have h_subset_card : (S.val \ F.val).card = S.val.card - F.val.card :=
              Finset.card_sdiff_of_subset hS.2
            simp only [S.property, F.property] at h_subset_card
            omega
          obtain ⟨x, hx_singleton⟩ := Finset.card_eq_one.mp h_card_diff
          have hx_in_diff : x ∈ S.val \ F.val := by rw [hx_singleton]; simp
          have hx_notin : x ∉ F.val := Finset.mem_sdiff.mp hx_in_diff |>.2
          have hx_in_choices : x ∈ fiberChoices F := by
            rw [mem_fiberChoices]
            exact hx_notin
          refine ⟨⟨x, by simp [hx_in_choices]⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_attach, true_and]
            have h_fiber_eq : fiberMember hr F x hx_notin = S := by
              ext y
              unfold fiberMember
              simp only
              have h_in_S : x ∈ S.val := Finset.mem_sdiff.mp hx_in_diff |>.1
              constructor
              · intro hy
                rw [Finset.mem_insert] at hy
                cases hy with
                | inl h => rw [h]; exact h_in_S
                | inr h => exact hS.2 h
              · intro hy
                by_cases h_eq : y = x
                · rw [Finset.mem_insert]; left; exact h_eq
                · rw [Finset.mem_insert]; right
                  by_contra hy_notin_F
                  -- y ∈ S but y ∉ F and y ≠ x, contradicts |S \ F| = 1
                  have : y ∈ S.val \ F.val := Finset.mem_sdiff.mpr ⟨hy, hy_notin_F⟩
                  rw [hx_singleton] at this
                  simp at this
                  exact h_eq this
            rw [h_fiber_eq]
            exact hS.1
          · have hx_notin' : x ∉ F.val := hx_notin
            have h_fiber_eq : fiberMember hr F x hx_notin' = S := by
              ext y
              unfold fiberMember
              simp only
              have h_in_S : x ∈ S.val := Finset.mem_sdiff.mp hx_in_diff |>.1
              constructor
              · intro hy
                rw [Finset.mem_insert] at hy
                cases hy with
                | inl h => rw [h]; exact h_in_S
                | inr h => exact hS.2 h
              · intro hy
                by_cases h_eq : y = x
                · rw [Finset.mem_insert]; left; exact h_eq
                · rw [Finset.mem_insert]; right
                  by_contra hy_notin_F
                  have : y ∈ S.val \ F.val := Finset.mem_sdiff.mpr ⟨hy, hy_notin_F⟩
                  rw [hx_singleton] at this
                  simp at this
                  exact h_eq this
            exact h_fiber_eq

      have h_lhs_expand : (∑ F : Slice n (r - 1), if i ∈ F.val then (fiberCount hr U F : ℝ) else 0) =
          ∑ F : Slice n (r - 1), ∑ S ∈ U,
            if i ∈ F.val ∧ F.val ⊆ S.val then (1 : ℝ) else 0 := by
        congr 1
        ext F
        rw [h_fiberCount_expand]
        split_ifs with hi
        · congr 1
          ext S
          simp only [hi, true_and]
        · simp only [hi, false_and, ite_false]
          exact Finset.sum_const_zero.symm

      -- Swap the order of summation
      have h_swap : (∑ F : Slice n (r - 1), ∑ S ∈ U,
            if i ∈ F.val ∧ F.val ⊆ S.val then (1 : ℝ) else 0) =
          ∑ S ∈ U, ∑ F : Slice n (r - 1),
            if i ∈ F.val ∧ F.val ⊆ S.val then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]

      -- For `i ∈ S`, the fibers `F ⊆ S` with `i ∈ F` are the sets `S \ {y}`, `y ∈ S \ {i}`;
      -- there are `|S| - 1` of them
      have h_count_fibers : ∀ S ∈ Finset.filter (fun S => i ∈ S.val) U,
          (∑ F : Slice n (r - 1), if i ∈ F.val ∧ F.val ⊆ S.val then (1 : ℝ) else 0) =
            (Finset.card S.val - 1 : ℝ) := by
        intro S hS
        simp only [Finset.mem_filter] at hS

        have h_sum_card : (∑ F : Slice n (r - 1), if i ∈ F.val ∧ F.val ⊆ S.val then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun F : Slice n (r - 1) => i ∈ F.val ∧ F.val ⊆ S.val)).card : ℝ) := by
          simp [Finset.sum_boole]

        rw [h_sum_card]

        have h_erase_card : (S.val.erase i).card = S.val.card - 1 := by
          rw [Finset.card_erase_of_mem hS.2]

        have h_erase_card_real : ((S.val.erase i).card : ℝ) = (S.val.card : ℝ) - 1 := by
          rw [h_erase_card, S.property]
          have : 1 ≤ r := Nat.one_le_of_lt hr
          rw [Nat.cast_sub this]
          norm_num

        rw [← h_erase_card_real]
        congr 1


        symm
        apply Finset.card_bij
          (fun (y : Fin n) (hy : y ∈ S.val.erase i) => ⟨S.val.erase y, by
            simp only [Finset.mem_erase] at hy
            rw [Finset.card_erase_of_mem hy.2, S.property]⟩)
        · -- y ∈ S.erase i → F = S.erase y is in the filtered set
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
          constructor
          · exact ⟨hy.1.symm, hS.2⟩
          · exact Finset.erase_subset _ _
        · -- Injectivity: if S.erase y₁ = S.erase y₂ then y₁ = y₂
          intro y₁ hy₁ y₂ hy₂ h_eq
          simp only [Finset.mem_erase] at hy₁ hy₂
          have h_val_eq : S.val.erase y₁ = S.val.erase y₂ := by
            have := congr_arg Subtype.val h_eq
            exact this
          -- y₁ is the unique element in S \ (S.erase y₁)
          have h1 : S.val \ (S.val.erase y₁) = {y₁} := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · intro ⟨hz_in_S, hz_not⟩
              by_contra hz_ne
              exact hz_not ⟨hz_ne, hz_in_S⟩
            · intro hz_eq
              subst hz_eq
              exact ⟨hy₁.2, fun h => h.1 rfl⟩
          -- y₂ is the unique element in S \ (S.erase y₂)
          have h2 : S.val \ (S.val.erase y₂) = {y₂} := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · intro ⟨hz_in_S, hz_not⟩
              by_contra hz_ne
              exact hz_not ⟨hz_ne, hz_in_S⟩
            · intro hz_eq
              subst hz_eq
              exact ⟨hy₂.2, fun h => h.1 rfl⟩
          -- Since S.erase y₁ = S.erase y₂, we have {y₁} = {y₂}
          have h_singleton : ({y₁} : Finset (Fin n)) = {y₂} := by
            calc ({y₁} : Finset (Fin n)) = S.val \ (S.val.erase y₁) := h1.symm
              _ = S.val \ (S.val.erase y₂) := by rw [h_val_eq]
              _ = {y₂} := h2
          simp only [Finset.singleton_inj] at h_singleton
          exact h_singleton
        · -- Surjectivity: every F in filtered set is S.erase y for some y ∈ S.erase i
          intro F hF
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
          -- F has cardinality r-1 and F ⊆ S with |S| = r, so S \ F has exactly one element
          have h_sdiff_card : (S.val \ F.val).card = 1 := by
            have hsub : F.val ⊆ S.val := hF.2
            have h1 : (S.val \ F.val).card + (S.val ∩ F.val).card = S.val.card :=
              Finset.card_sdiff_add_card_inter _ _
            have h2 : S.val ∩ F.val = F.val := Finset.inter_eq_right.mpr hsub
            rw [h2, S.property, F.property] at h1
            omega
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h_sdiff_card
          have hy_mem : y ∈ S.val ∧ y ∉ F.val := by
            rw [← Finset.mem_sdiff, hy_eq]
            exact Finset.mem_singleton_self y
          have hy_in_erase_i : y ∈ S.val.erase i := by
            refine Finset.mem_erase.mpr ⟨?_, hy_mem.1⟩
            intro h_yi
            subst h_yi
            exact hy_mem.2 hF.1
          use y, hy_in_erase_i
          apply Subtype.ext
          ext x
          constructor
          · intro hx_in_erase
            -- x ∈ S.erase y → x ∈ F
            have ⟨hx_ne_y, hx_in_S⟩ := Finset.mem_erase.mp hx_in_erase
            by_contra hx_not_in_F
            have : x ∈ S.val \ F.val := Finset.mem_sdiff.mpr ⟨hx_in_S, hx_not_in_F⟩
            rw [hy_eq] at this
            have := Finset.mem_singleton.mp this
            exact hx_ne_y this
          · intro hx_in_F
            -- x ∈ F → x ∈ S.erase y
            refine Finset.mem_erase.mpr ⟨?_, hF.2 hx_in_F⟩
            intro hx_eq_y
            subst hx_eq_y
            exact hy_mem.2 hx_in_F

      -- Slices `S` with `i ∉ S` contribute `0`
      have h_rhs_restrict : (∑ S ∈ U, ∑ F : Slice n (r - 1),
            if i ∈ F.val ∧ F.val ⊆ S.val then (1 : ℝ) else 0) =
          ∑ S ∈ Finset.filter (fun S => i ∈ S.val) U, ∑ F : Slice n (r - 1),
            if i ∈ F.val ∧ F.val ⊆ S.val then (1 : ℝ) else 0 := by
        symm
        apply Finset.sum_subset
        · exact Finset.filter_subset _ _
        · intro S hS hS_not_in_filter
          simp only [Finset.mem_filter, not_and] at hS_not_in_filter
          have h_i_notin : i ∉ S.val := hS_not_in_filter hS
          apply Finset.sum_eq_zero
          intro F _
          split_ifs with hcond
          · -- Contradiction: i ∈ F and F ⊆ S imply i ∈ S
            have : i ∈ S.val := hcond.2 hcond.1
            exact absurd this h_i_notin
          · rfl

      rw [h_lhs_expand, h_swap, h_rhs_restrict]
      apply Finset.sum_congr rfl
      intro S hS
      simp only [Finset.mem_filter] at hS
      exact h_count_fibers S (Finset.mem_filter.mpr hS)

    -- Part 2: the `fiberMember F i` terms count the pairs with `y = i`, one for each `S`
    have h_part2 : (∑ F : Slice n (r - 1), if h : i ∉ F.val
        then (if fiberMember hr F i h ∈ U then 1 else 0) else 0) =
        (∑ S ∈ Finset.filter (fun S => i ∈ S.val) U, (1 : ℝ)) := by
      -- Bijection `S ↦ S \ {i}`, with inverse `F ↦ F ∪ {i}`
      symm
      refine Finset.sum_bij_ne_zero (fun S hS _ => ⟨S.val.erase i, ?_⟩) ?_ ?_ ?_ ?_

      · -- `S \ {i}` has `r - 1` elements
        simp only [Finset.mem_filter] at hS
        rw [Finset.card_erase_of_mem hS.2, S.property]

      · -- membership in the target
        intro S hS _
        exact Finset.mem_univ _

      · -- injectivity
        intro S₁ hS₁ _ S₂ hS₂ _ h_eq
        simp only [Finset.mem_filter] at hS₁ hS₂
        suffices h_val_eq : S₁.val = S₂.val by
          apply Subtype.ext
          exact h_val_eq
        have h_erase_eq : S₁.val.erase i = S₂.val.erase i := by injection h_eq
        have hS₁_notin : i ∉ S₁.val.erase i := by simp
        have hS₂_notin : i ∉ S₂.val.erase i := by simp
        calc S₁.val = insert i (S₁.val.erase i) := (Finset.insert_erase hS₁.2).symm
          _ = insert i (S₂.val.erase i) := by rw [h_erase_eq]
          _ = S₂.val := Finset.insert_erase hS₂.2

      · -- Surjectivity onto the support
        intro F _ hF_nonzero
        by_cases h_cond : i ∉ F.val
        · have h_in_U : fiberMember hr F i h_cond ∈ U := by
            by_contra h_not_in
            simp only [h_cond, h_not_in, ite_false] at hF_nonzero
            exact hF_nonzero rfl
          use fiberMember hr F i h_cond
          refine ⟨?_, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            exact ⟨h_in_U, by simp [fiberMember]⟩
          · norm_num
          · apply Subtype.ext
            classical
            simp [fiberMember, h_cond]
        · -- `i ∈ F`: the term is `0`
          exfalso
          simp only [h_cond, dite_false] at hF_nonzero
          exact hF_nonzero rfl

      · -- Values agree
        intro a ha _
        simp only [Finset.mem_filter] at ha
        have h_not_in_erased : i ∉ (a.val.erase i : Finset (Fin n)) := by simp
        have h_fiber_eq_a : fiberMember hr ⟨a.val.erase i, by rw [Finset.card_erase_of_mem ha.2, a.property]⟩ i h_not_in_erased = a := by
          classical
          apply Subtype.ext
          simp [fiberMember, ha.2]
        simp [h_not_in_erased, h_fiber_eq_a, ha.1]

    -- `(r - 1) + 1 = r` pairs for each `S`
    rw [h_part1, h_part2]
    rw [← Finset.sum_add_distrib]
    congr 1
    ext S
    have hcard : Finset.card S.val = r := S.property
    simp only [hcard]
    have : (r : ℝ) - 1 + 1 = r := by ring
    exact this

  rw [h_lhs, h_rhs]


end -- noncomputable section

end
end Slice
