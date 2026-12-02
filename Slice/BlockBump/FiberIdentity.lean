import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Slice.Profile.Identity
import Slice.BlockBump.BlockAverage
import Slice.Probability
import Slice.Card
import Slice.BlockBump.FiberCounting
open Finset

/-!
# Block bump argument: the block-average identity

For a left-compressed family `U` of `r`-slices and the block `A_m = {0, …, m-1}`, this file
expresses the sum of the conditional means `αᵢ = conditionalMean (indicator U) i` over `i < m` as an
average over fiber bases `F` (the `(r-1)`-slices), using the fiber counts `T(F) = fiberCount F`
and the pair decomposition of `Slice.BlockBump.FiberCounting`.

## Main results

* `fiber_block_min_formula`: the number of `i < m` with `i ∉ F` and `F ∪ {i} ∈ U` is
  `min(T(F), |A_m \ F|)`.
* `fiber_block_sum_identity`: the per-fiber block sum equals
  `|F ∩ A_m| · T(F) + min(T(F), |A_m \ F|)`.
* `conditionalMean_indicator_count`, `pair_decompose_coord_count_div`, `slice_card_ratio`: the
  normalizations used to pass from counts to averages.
* `sum_conditionalMean_block_identity`: the block-average identity
  `∑_{i<m} αᵢ = (1/(θN)) · E_F[|F ∩ A_m| · T(F) + min(T(F), |A_m \ F|)]`, with `θ = r/n` and
  `N = n - r + 1`.

Part of the block-bump argument (see `Slice.BlockBump`).
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/--
**Min formula for fiber contributions to a block.**

For a left-compressed family `U` and fiber base `F`, the number of block coordinates `i < m`
with `i ∉ F` and `F ∪ {i} ∈ U` equals `min(T(F), |A_m \ F|)`, where `A_m = block n m` and
`T(F) = fiberCount F`.

By left-compression, the accepted coordinates are the `T(F)` coordinates outside `F` of smallest
rank (`leftCompressed_threshold_characterization`). The block `A_m` is also an initial segment
`{0, ..., m-1}`, so the two sets intersect in `min(T(F), |A_m \ F|)` coordinates.
-/
lemma _root_.Slice.UniqueTester.fiber_block_min_formula
    (hr : 0 < r) (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (m : ℕ) (hm : m ≤ n)
    (F : Slice n (r - 1)) :
  let A_m := block n m hm
  let A_minus_K := Finset.card (A_m \ F.val)
  let T := fiberCount hr U F
  (∑ i : Fin m, if h : Fin.castLE hm i ∉ F.val
      then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0)
    else 0) =
  (min T A_minus_K : ℝ) := by
  intro A_m A_minus_K T
  show (∑ i : Fin m, if h : Fin.castLE hm i ∉ F.val then
        (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0)
      else 0) = (min (fiberCount hr U F) (Finset.card (A_m \ F.val)) : ℝ)

  -- The sum counts `|{i < m : i ∉ F ∧ F ∪ {i} ∈ U}|`; note `Fin.castLE hm i ∈ A_m` for all `i < m`

  -- The sum as a cardinality
  have h_eq_card : (∑ i : Fin m, if h : Fin.castLE hm i ∉ F.val then
        (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0)
      else 0) =
      (Finset.card (Finset.filter (fun i : Fin m => Fin.castLE hm i ∉ F.val ∧
        Fin.castLE hm i ∈ A_m \ F.val ∧
        (∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U)) Finset.univ) : ℝ) := by
    have h_all_in_Am : ∀ i : Fin m, Fin.castLE hm i ∈ A_m := by
      intro i
      unfold A_m block
      simp [Finset.mem_image]
    conv_lhs =>
      arg 2
      ext i
      rw [show (if h : Fin.castLE hm i ∉ F.val then
            (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0)
          else 0) =
          (if Fin.castLE hm i ∉ F.val ∧ Fin.castLE hm i ∈ A_m \ F.val ∧
            (∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U)
          then (1 : ℝ) else 0) by
        by_cases h : Fin.castLE hm i ∉ F.val
        · simp [h, h_all_in_Am i, Finset.mem_sdiff]
        · simp [h]]
    symm
    have h_card_eq_sum : (Finset.card (Finset.filter (fun i => Fin.castLE hm i ∉ F.val ∧
            Fin.castLE hm i ∈ A_m \ F.val ∧
            (∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U)) Finset.univ) : ℝ) =
        ∑ i : Fin m, if (Fin.castLE hm i ∉ F.val ∧ Fin.castLE hm i ∈ A_m \ F.val ∧
            (∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U))
          then (1 : ℝ) else 0 := by
      simp_rw [← Finset.sum_boole]
    exact h_card_eq_sum

  rw [h_eq_card]

  -- `Fin.castLE hm i ∈ A_m \ F` already implies `Fin.castLE hm i ∉ F`
  have h_simp_filter : (Finset.filter (fun i : Fin m => Fin.castLE hm i ∉ F.val ∧
        Fin.castLE hm i ∈ A_m \ F.val ∧
        (∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U)) Finset.univ) =
      (Finset.filter (fun i : Fin m =>
        ∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U) Finset.univ) := by
    ext i
    simp [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff]
    constructor
    · intro ⟨_, ⟨_, _⟩, hex⟩
      exact hex
    · intro hex
      obtain ⟨h, h_in_U⟩ := hex
      refine ⟨h, ⟨?_, h⟩, h, h_in_U⟩
      unfold A_m block
      simp only [Finset.mem_image, Finset.mem_univ]
      exact ⟨i, trivial, rfl⟩

  rw [h_simp_filter]



  show (Finset.card (Finset.filter (fun i : Fin m =>
        ∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U) Finset.univ) : ℝ) =
      (min (fiberCount hr U F) (Finset.card (A_m \ F.val)) : ℝ)


  -- Downward closure: if `x < y` lie outside `F` and `F ∪ {y} ∈ U`, then `F ∪ {x} ∈ U`
  have h_downward : ∀ (x y : Fin n), x < y → x ∉ F.val → y ∉ F.val →
      (∃ hy : y ∉ F.val, fiberMember hr F y hy ∈ U) →
      (∃ hx : x ∉ F.val, fiberMember hr F x hx ∈ U) := by
    intro x y hxy hx_notin hy_notin ⟨hy_proof, hy_in_U⟩
    use hx_notin

    -- `shift x y (F ∪ {y}) = F ∪ {x}`
    have h_shift_eq : Slice.shift x y hxy (fiberMember hr F y hy_proof) =
        fiberMember hr F x hx_notin := by
      ext i
      unfold Slice.shift fiberMember
      classical
      simp only
      have hy_mem : y ∈ (insert y F.val : Finset (Fin n)) := Finset.mem_insert_self y F.val
      have hx_nmem : x ∉ (insert y F.val : Finset (Fin n)) := by
        simp [Finset.mem_insert, ne_of_lt hxy, hx_notin]
      rw [dite_eq_left (show y ∈ insert y F.val ∧ x ∉ insert y F.val from ⟨hy_mem, hx_nmem⟩)]
      simp only [Finset.erase_insert hy_notin]

    rw [← h_shift_eq]
    exact hU_compressed hxy hy_in_U

  -- Accepted coordinates are those of rank `< T` (threshold characterization), so we count
  -- `|{x ∈ [0,m) : x ∉ F ∧ rank_F(x) < T}|`

  let C := (Finset.univ : Finset (Fin n)) \ F.val  -- the complement of `F`

  let OurSet := Finset.filter (fun i : Fin m =>
    ∃ h : Fin.castLE hm i ∉ F.val, fiberMember hr F (Fin.castLE hm i) h ∈ U) Finset.univ


  -- Threshold characterization: `F ∪ {x} ∈ U` iff `rank_F(x) < fiberCount`
  have h_rank_char : ∀ (x : Fin n) (hx : x ∉ F.val),
      (fiberMember hr F x hx ∈ U) ↔ fiberRank F x < fiberCount hr U F := by
    intro x hx
    have := leftCompressed_threshold_characterization hr U hU_compressed F x hx
    exact this

  have h_ourset_eq : Finset.card OurSet = Finset.card (Finset.filter (fun i : Fin m =>
      Fin.castLE hm i ∉ F.val ∧ fiberRank F (Fin.castLE hm i) < fiberCount hr U F) Finset.univ) := by
    congr 1
    ext i
    simp [OurSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h, h_mem⟩
      constructor
      · exact h
      · rw [← h_rank_char (Fin.castLE hm i) h]
        exact h_mem
    · intro ⟨h_notin, h_rank⟩
      use h_notin
      rw [h_rank_char (Fin.castLE hm i) h_notin]
      exact h_rank

  -- Case analysis on `|C ∩ A_m|` against `T`
  let T := fiberCount hr U F
  let C_cap_Am := C ∩ (Finset.filter (fun x : Fin n => x.val < m) Finset.univ)


  show (Finset.card OurSet : ℝ) = (min T (Finset.card (A_m \ F.val)) : ℝ)

  -- `A_m \ F` and `C ∩ {x < m}` have the same cardinality, since
  -- `A_m = {Fin.castLE hm i | i < m} = {x : x.val < m}`
  have h_am_eq_c_cap : Finset.card (A_m \ F.val) = Finset.card C_cap_Am := by
    unfold A_m block C_cap_Am C
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
               Finset.mem_image, true_and]
    constructor
    · intro h
      obtain ⟨h_img, hx_notin⟩ := h
      obtain ⟨i, _, rfl⟩ := h_img
      exact ⟨hx_notin, i.2⟩
    · intro ⟨hx_notin, hx_lt⟩
      constructor
      · use ⟨x.val, hx_lt⟩
        constructor
      · exact hx_notin

  rw [h_am_eq_c_cap]

  by_cases h_case : Finset.card C_cap_Am ≤ T
  · -- Case 1: `|C ∩ A_m| ≤ T`. Every `x ∈ C ∩ A_m` has `rank_F(x) < |C ∩ A_m| ≤ T`, since the rank
    -- counts elements of `C` strictly below `x`, all of which lie in `C ∩ A_m`; so all of `C ∩ A_m`
    -- is accepted

    have h_all_accepted : ∀ i : Fin m, Fin.castLE hm i ∈ C_cap_Am →
        fiberRank F (Fin.castLE hm i) < T := by
      intro i hi

      have h_rank_def : fiberRank F (Fin.castLE hm i) =
          Finset.card (Finset.filter (fun y => y ∉ F.val ∧ y < Fin.castLE hm i) Finset.univ) := by
        rfl

      have h_rank_lt : fiberRank F (Fin.castLE hm i) < Finset.card C_cap_Am := by
        rw [h_rank_def]
        apply Finset.card_lt_card
        constructor
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨hx_notin, hx_lt⟩ := hx
          simp [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ]
          constructor
          · exact hx_notin
          · -- x.val < (Fin.castLE hm i).val = i.val < m
            have hi_val : (Fin.castLE hm i).val = i.val := rfl
            calc x.val < (Fin.castLE hm i).val := hx_lt
                _ = i.val := hi_val
                _ < m := i.2
        · intro h_contra
          have hi_not_in_rank : Fin.castLE hm i ∉ Finset.filter (fun y => y ∉ F.val ∧ y < Fin.castLE hm i) Finset.univ := by
            intro h_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h_mem
            obtain ⟨_, h_lt⟩ := h_mem
            exact Nat.lt_irrefl _ h_lt
          have hi_in_cap : Fin.castLE hm i ∈ C_cap_Am := hi
          exact hi_not_in_rank (h_contra hi_in_cap)

      calc fiberRank F (Fin.castLE hm i) < Finset.card C_cap_Am := h_rank_lt
          _ ≤ T := h_case

    have h_ourset_eq_c_cap : Finset.card OurSet = Finset.card C_cap_Am := by
      have h_sets_eq : OurSet = Finset.filter (fun i : Fin m => Fin.castLE hm i ∈ C_cap_Am) Finset.univ := by
        ext i
        simp only [OurSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h_notin, h_in_U⟩
          simp only [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨h_notin, ?_⟩
          -- (Fin.castLE hm i).val = i.val < m
          show (Fin.castLE hm i).val < m
          calc (Fin.castLE hm i).val = i.val := rfl
              _ < m := i.2
        · intro hi_in_cap
          simp only [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi_in_cap
          obtain ⟨h_notin, h_lt⟩ := hi_in_cap
          refine ⟨h_notin, ?_⟩
          rw [h_rank_char (Fin.castLE hm i) h_notin]
          apply h_all_accepted
          simp only [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h_notin, h_lt⟩
      rw [h_sets_eq]
      -- Count via the injection `Fin.castLE : Fin m → Fin n`
      have h_bij : ∀ x y : Fin m, Fin.castLE hm x = Fin.castLE hm y → x = y := by
        intro x y h
        exact Fin.castLE_injective hm h

      apply Finset.card_bij (fun (i : Fin m) (_ : i ∈ Finset.filter (fun i => Fin.castLE hm i ∈ C_cap_Am) Finset.univ) => Fin.castLE hm i)
      · intro i hi
        simp [Finset.mem_filter, Finset.mem_univ] at hi
        exact hi
      · -- Injectivity
        intro i hi j hj h_eq
        exact h_bij i j h_eq
      · -- Surjectivity
        intro x hx
        simp [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff] at hx
        rcases hx with ⟨hx_notin, hx_lt⟩
        use ⟨x.val, hx_lt⟩
        refine ⟨?_, ?_⟩
        · simp [Finset.mem_filter, Finset.mem_univ, C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff]
          exact hx_notin
        · ext
          rfl

    rw [h_ourset_eq_c_cap]
    show (Finset.card C_cap_Am : ℝ) = (min T (Finset.card C_cap_Am) : ℝ)
    rw [← Nat.cast_min]
    congr 1
    exact (Nat.min_eq_right h_case).symm

  · -- Case 2: `T < |C ∩ A_m|`. Exactly `T` elements of `C` have rank `< T`, and all of them lie
    -- below `m`, since every element of `C` at or above `m` has rank `≥ |C ∩ A_m| > T`

    push Not at h_case
    have h_t_le : T ≤ Finset.card C_cap_Am := Nat.le_of_lt h_case

    have h_ourset_eq_t : Finset.card OurSet = T := by

      have h_ourset_subset : OurSet = Finset.filter (fun i : Fin m => Fin.castLE hm i ∈ C_cap_Am ∧ fiberRank F (Fin.castLE hm i) < T) Finset.univ := by
        ext i
        simp only [OurSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h_notin, h_in_U⟩
          simp only [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨h_notin, ?_⟩, ?_⟩
          · show (Fin.castLE hm i).val < m
            calc (Fin.castLE hm i).val = i.val := rfl
                _ < m := i.2
          · rw [h_rank_char (Fin.castLE hm i) h_notin] at h_in_U
            exact h_in_U
        · intro ⟨hi_mem, h_rank_lt⟩
          simp only [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
          obtain ⟨h_notin, _⟩ := hi_mem
          refine ⟨h_notin, ?_⟩
          rw [h_rank_char (Fin.castLE hm i) h_notin]
          exact h_rank_lt

      rw [h_ourset_subset]


      -- Exactly `T` elements of `C` have rank `< T`: by the threshold characterization these are
      -- the accepted coordinates, counted by `fiberCount`
      have h_total_accepted : Finset.card (Finset.filter (fun x : Fin n => x ∉ F.val ∧ fiberRank F x < T) Finset.univ) = T := by
        have h_eq : Finset.filter (fun x : Fin n => x ∉ F.val ∧ fiberRank F x < T) Finset.univ =
                    Finset.filter (fun x : Fin n => ∃ (h : x ∉ F.val), fiberMember hr F x h ∈ U) Finset.univ := by
          ext x
          simp [Finset.mem_filter, Finset.mem_univ]
          constructor
          · intro ⟨hx_notin, hx_rank⟩
            use hx_notin
            rw [h_rank_char x hx_notin]
            exact hx_rank
          · intro ⟨hx_notin, hx_in_U⟩
            constructor
            · exact hx_notin
            · rw [h_rank_char x hx_notin] at hx_in_U
              exact hx_in_U

        rw [h_eq]
        show Finset.card (Finset.filter (fun x => ∃ h, fiberMember hr F x h ∈ U) Finset.univ) = T
        unfold T fiberCount

        have h_filter_eq : Finset.filter (fun x => ∃ h, fiberMember hr F x h ∈ U) Finset.univ =
                           Finset.filter (fun x => ∃ h, fiberMember hr F x h ∈ U) (fiberChoices F) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fiberChoices]
          constructor
          · intro ⟨h, hmem⟩
            constructor
            · exact h
            · use h, hmem
          · intro ⟨h_notin, hex⟩
            rcases hex with ⟨h, hmem⟩
            use h

        rw [h_filter_eq]



        show Finset.card (Finset.filter (fun x => ∃ h, fiberMember hr F x h ∈ U) (fiberChoices F)) = fiberCount hr U F

        simp only [fiberCount]

        apply Finset.card_bij (fun (a : Fin n) (ha : a ∈ Finset.filter (fun x => ∃ h, fiberMember hr F x h ∈ U) (fiberChoices F)) =>
          ⟨a, by simp only [Finset.mem_filter] at ha; exact ha.1⟩)
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_attach, true_and]
          have : a ∈ Finset.filter (fun x => ∃ h, fiberMember hr F x h ∈ U) (fiberChoices F) := ha
          simp only [Finset.mem_filter] at this
          rcases this with ⟨ha_in_fiber, ⟨h, hmem⟩⟩
          have ha_notin : a ∉ F.val := mem_fiberChoices.mp ha_in_fiber
          have : fiberMember hr F a h = fiberMember hr F a ha_notin := by rfl
          rw [this]
          exact hmem
        · intro a b _ _ hab
          simpa using hab
        · intro ⟨b, hb_mem⟩ hb_filter
          simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hb_filter
          have hb_notin : b ∉ F.val := mem_fiberChoices.mp hb_mem
          use b
          refine ⟨?_, rfl⟩
          simp only [Finset.mem_filter]
          exact ⟨hb_mem, hb_notin, hb_filter⟩


      -- Every element of `C` with rank `< T` has value `< m`
      have h_all_accepted_in_m : ∀ x : Fin n, x ∈ C → fiberRank F x < T → x.val < m := by
        intro x hx_in_C hx_rank
        by_contra h_contra
        push Not at h_contra
        have hx_not_in_cap : x ∉ C_cap_Am := by
          simp only [C_cap_Am, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          intro ⟨_, hx_lt⟩
          exact Nat.not_lt.mpr h_contra hx_lt

        -- If `x.val ≥ m`, the rank of `x` counts all of `C_cap_Am`, so
        -- `T < |C_cap_Am| ≤ rank x < T`
        have h_rank_lower_bound : Finset.card C_cap_Am ≤ fiberRank F x := by
          unfold fiberRank
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [C_cap_Am, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨hy_in_C, hy_lt_m⟩ := hy
          unfold C at hy_in_C
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy_in_C
          constructor
          · exact hy_in_C
          · calc y.val < m := hy_lt_m
                _ ≤ x.val := h_contra

        have : T < fiberRank F x := Nat.lt_of_lt_of_le h_case h_rank_lower_bound
        omega

      -- The filtered set is `{x ∈ C : rank x < T}` restricted to `[0, m)`
      have h_filter_eq : Finset.filter (fun i : Fin m => Fin.castLE hm i ∈ C_cap_Am ∧ fiberRank F (Fin.castLE hm i) < T) Finset.univ =
          Finset.filter (fun i : Fin m => Fin.castLE hm i ∉ F.val ∧ fiberRank F (Fin.castLE hm i) < T) Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hi_in_cap, hi_rank⟩
          simp only [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi_in_cap
          exact ⟨hi_in_cap.1, hi_rank⟩
        · intro ⟨hi_notin, hi_rank⟩
          constructor
          · simp only [C_cap_Am, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact hi_notin
            · show (Fin.castLE hm i).val < m
              calc (Fin.castLE hm i).val = i.val := rfl
                  _ < m := i.2
          · exact hi_rank

      rw [h_filter_eq]

      -- Bijection via `Fin.castLE` with the `T` elements of `C` of rank `< T`

      have h_bij_with_total : Finset.card (Finset.filter (fun i : Fin m => Fin.castLE hm i ∉ F.val ∧ fiberRank F (Fin.castLE hm i) < T) Finset.univ) =
          Finset.card (Finset.filter (fun x : Fin n => x ∉ F.val ∧ fiberRank F x < T) Finset.univ) := by
        apply Finset.card_bij (fun (i : Fin m) (_ : i ∈ Finset.filter (fun i => Fin.castLE hm i ∉ F.val ∧ fiberRank F (Fin.castLE hm i) < T) Finset.univ) =>
          Fin.castLE hm i)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · -- Injectivity
          intro i hi j hj h_eq
          exact Fin.castLE_injective hm h_eq
        · -- Surjectivity: every accepted element has value < m
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨hx_notin, hx_rank⟩ := hx
          have hx_in_C : x ∈ C := by
            simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact hx_notin
          have hx_lt_m : x.val < m := h_all_accepted_in_m x hx_in_C hx_rank
          use ⟨x.val, hx_lt_m⟩
          refine ⟨?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · show Fin.castLE hm ⟨x.val, hx_lt_m⟩ ∉ F.val
              simp only [Fin.castLE]
              exact hx_notin
            · show fiberRank F (Fin.castLE hm ⟨x.val, hx_lt_m⟩) < T
              simp only [Fin.castLE]
              exact hx_rank
          · ext
            simp only [Fin.castLE]

      rw [h_bij_with_total, h_total_accepted]

    rw [h_ourset_eq_t]
    show (T : ℝ) = (min T (Finset.card C_cap_Am) : ℝ)
    rw [← Nat.cast_min]
    congr 1
    exact (Nat.min_eq_left h_t_le).symm

/--
**Per-fiber block-sum identity.** For a left-compressed `U` and fiber base `F`,
`∑_{i<m} ([i ∈ F] · T(F) + [i ∉ F] · 1_U(F ∪ {i})) = |F ∩ A_m| · T(F) + min(T(F), |A_m \ F|)`:
the coordinates of `F ∩ A_m` contribute `T(F)` each, and the coordinates of `A_m \ F` contribute
`min(T(F), |A_m \ F|)` in total (`fiber_block_min_formula`).
-/
lemma _root_.Slice.UniqueTester.fiber_block_sum_identity
    (hr : 0 < r) (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (m : ℕ) (hm : m ≤ n)
    (F : Slice n (r - 1)) :
  let A_m := block n m hm
  let K_cap_A := Finset.card (F.val ∩ A_m)
  let A_minus_K := Finset.card (A_m \ F.val)
  let T := fiberCount hr U F
  (∑ i : Fin m,
      ((if Fin.castLE hm i ∈ F.val then (T : ℝ) else 0)
     + (if h : Fin.castLE hm i ∉ F.val
        then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0)
        else 0)))
  =
  (K_cap_A : ℝ) * T + (min T A_minus_K : ℝ) := by
  classical
  intro A_m K_cap_A A_minus_K T

  -- Split the sum into its two parts
  have h_split : (∑ i : Fin m,
      ((if Fin.castLE hm i ∈ F.val then (T : ℝ) else 0)
     + (if h : Fin.castLE hm i ∉ F.val
        then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0)
        else 0))) =
    (∑ i : Fin m, if Fin.castLE hm i ∈ F.val then (T : ℝ) else 0) +
    (∑ i : Fin m, if h : Fin.castLE hm i ∉ F.val then
      (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0) else 0) := by
    rw [← Finset.sum_add_distrib]

  rw [h_split]
  congr 1

  -- Part 1: `∑_i [i ∈ F] · T = |F ∩ A_m| · T`
  · -- Count elements in F ∩ A_m
    have h_count : (∑ i : Fin m, if Fin.castLE hm i ∈ F.val then (1 : ℝ) else 0) = K_cap_A := by
      have : (∑ i : Fin m, if Fin.castLE hm i ∈ F.val then (1 : ℝ) else 0) =
             (Finset.card (Finset.filter (fun i => Fin.castLE hm i ∈ F.val) Finset.univ) : ℝ) := by
        simp_rw [← Finset.sum_boole]
      rw [this]
      congr 1
      -- The filter is in bijection with `F ∩ A_m` via `Fin.castLE`
      apply Finset.card_bij (fun i (_ : i ∈ Finset.filter (fun i => Fin.castLE hm i ∈ F.val) Finset.univ) =>
        Fin.castLE hm i)
      · intro i hi
        simp only [Finset.mem_filter] at hi
        simp only [A_m, block, Finset.mem_inter, Finset.mem_image]
        constructor
        · exact hi.2
        · use i
          constructor
          · exact Finset.mem_univ i
          · rfl
      · intro i _ j _ hij
        exact Fin.castLE_injective hm hij
      · intro x hx
        -- `A_m = block n m hm` is the image of `Fin.castLE hm`, so `x = Fin.castLE hm i` for
        -- some `i`
        have hx_F : x ∈ F.val := by
          simp only [Finset.mem_inter] at hx
          exact hx.1
        have hx_Am : x ∈ A_m := by
          simp only [Finset.mem_inter] at hx
          exact hx.2
        simp only [A_m, block, Finset.mem_image] at hx_Am
        obtain ⟨i, _, h_eq⟩ := hx_Am
        use i
        refine ⟨?_, ?_⟩
        · simp only [Finset.mem_filter]
          constructor
          · exact Finset.mem_univ i
          · rw [h_eq]
            exact hx_F
        · exact h_eq

    have h_factor_T : (∑ i : Fin m, if Fin.castLE hm i ∈ F.val then (T : ℝ) else 0) =
                      (∑ i : Fin m, if Fin.castLE hm i ∈ F.val then (1 : ℝ) else 0) * T := by
      have : ∀ i : Fin m, (if Fin.castLE hm i ∈ F.val then (T : ℝ) else 0) =
                          (if Fin.castLE hm i ∈ F.val then (1 : ℝ) else 0) * T := by
        intro i
        by_cases hi : Fin.castLE hm i ∈ F.val <;> simp [hi]
      simp_rw [this, ← Finset.sum_mul]

    rw [h_factor_T, h_count]

  -- Part 2: the coordinates outside `F` contribute `min(T, |A_m \ F|)`
  · exact fiber_block_min_formula hr U hU_compressed m hm F

/-- For `0 < r ≤ n`, the conditional mean of `indicator U` at `i` is
`|{S ∈ U : i ∈ S}| / ((r/n) · |Slice n r|)`. -/
lemma _root_.Slice.UniqueTester.conditionalMean_indicator_count
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
  conditionalMean (indicator U) i
    =
  (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) /
  ((r / n) * (Fintype.card (Slice n r) : ℝ)) := by
  classical
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr hrn
  have hr_pos_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h_theta := r_div_n_ne_zero hr hn_pos

  -- `conditionalMean_indicator` gives the ratio of counts; the denominator
  -- `|{S : i ∈ S}| = (r/n) · |Slice n r|` by `prob_coord_present`
  rw [conditionalMean_indicator hr hrn U i]


  -- `Slice n r` is nonempty
  have h_total_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    apply Nat.cast_pos.mpr
    rw [Fintype.card_pos_iff]
    let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hrn)
    have hS : S.card = r := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn)]
      exact Fintype.card_fin r
    exact ⟨⟨S, hS⟩⟩

  have h_prob := prob_coord_present hr hrn i
  unfold avg at h_prob

  have h_denom_sum : (∑ S : Slice n r, if i ∈ S.val then (1 : ℝ) else 0) =
      (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) Finset.univ) : ℝ) := by
    rw [Finset.sum_boole]

  rw [h_denom_sum] at h_prob

  have h_card_eq : (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) Finset.univ) : ℝ) =
      (r / n) * (Fintype.card (Slice n r) : ℝ) := by
    field_simp [h_total_pos.ne'] at h_prob ⊢
    exact h_prob

  congr 1

/-- The pair decomposition `pair_decompose_coord_count` divided by `r`:
`|{S ∈ U : i ∈ S}| = (1/r) · ∑_F ([i ∈ F] · fiberCount F + [i ∉ F] · 1_U(F ∪ {i}))`. -/
lemma _root_.Slice.UniqueTester.pair_decompose_coord_count_div
    (hr : 0 < r) (U : Finset (Slice n r)) (i : Fin n) :
  (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ)
    =
  (1 / (r : ℝ)) *
    ∑ F : Slice n (r - 1),
      ( (if i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
      + (if h : i ∉ F.val
         then (if fiberMember hr F i h ∈ U then 1 else 0)
         else 0) ) := by
  classical
  have h := pair_decompose_coord_count hr U i
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)
  field_simp [hr0] at h ⊢
  linarith

/-- Slice cardinality ratio: `r · |Ω(n, r)| = (n - r + 1) · |Ω(n, r-1)|` for `0 < r ≤ n`. -/
lemma _root_.Slice.UniqueTester.slice_card_ratio (hr : 0 < r) (hrn : r ≤ n) :
  (r : ℝ) * (Fintype.card (Slice n r) : ℝ)
    = (n - r + 1 : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ) := by
  rw [slice_card_eq_choose, slice_card_eq_choose (n:=n) (r:=r-1)]
  -- `r · C(n, r) = (n - r + 1) · C(n, r-1)`, from `Nat.choose_mul_succ_eq` and Pascal's rule
  have hr1 : 1 ≤ r := hr
  have h_binom : r * Nat.choose n r = (n - r + 1) * Nat.choose n (r - 1) := by
    have h1 : n.choose r * (n + 1) = (n + 1).choose r * (n + 1 - r) :=
      Nat.choose_mul_succ_eq n r
    have h_pascal : (n + 1).choose r = n.choose (r - 1) + n.choose r := by
      rw [Nat.choose_succ_left n r hr]
    rw [h_pascal] at h1
    rw [Nat.add_mul] at h1
    have h_le : r ≤ n := hrn
    have h_sub : n + 1 - r = n - r + 1 := by omega
    have h2 : n.choose r * (n + 1) = n.choose (r - 1) * (n - r + 1) + n.choose r * (n - r + 1) := by
      rw [← h_sub]; exact h1
    have h_split : n + 1 = n - r + 1 + r := by omega
    rw [h_split, Nat.mul_add] at h2
    have h3 : n.choose r * r = n.choose (r - 1) * (n - r + 1) := by
      have : n.choose r * (n - r + 1) + n.choose r * r =
             n.choose (r - 1) * (n - r + 1) + n.choose r * (n - r + 1) := h2
      omega
    rw [Nat.mul_comm (n.choose r) r, Nat.mul_comm (n.choose (r - 1)) (n - r + 1)] at h3
    exact h3
  have h_real : (r : ℝ) * (n.choose r : ℝ) = ((n - r + 1) : ℝ) * (n.choose (r - 1) : ℝ) := by
    norm_cast
  exact h_real

/-- Convert a sum normalized by the size of a slice to the adjacent slice normalization. -/
lemma normalizeAdjacentSliceSum {r N θ a b : ℝ}
    (hr : r ≠ 0) (hN : N ≠ 0) (hθ : θ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcard : r * a = N * b) (s : ℝ) :
    ((1 / r) * s) / (θ * a) = (1 / (θ * N)) * (s / b) := by
  calc
    ((1 / r) * s) / (θ * a) = s / (θ * (r * a)) := by field_simp
    _ = s / (θ * (N * b)) := by rw [hcard]
    _ = (1 / (θ * N)) * (s / b) := by field_simp

set_option maxHeartbeats 20000 in
/--
**Block-average identity**: the sum of conditional means over a block.

For `0 < r < n`, a left-compressed family `U` and the block `A_m = {0, ..., m-1}`, the conditional
means `αᵢ = conditionalMean (indicator U) i` satisfy
`∑_{i < m} αᵢ = (1/(θN)) · E_F[|F ∩ A_m| · T(F) + min{T(F), |A_m \ F|}]`,
where `θ = r/n`, `N = n - r + 1`, `T(F) = fiberCount(F)`, and `E_F` is the average over the
`(r-1)`-slices `F`.

Left-compression is needed: the min formula relies on accepted coordinates forming
an initial segment of the fiber complement.

Proof outline:
1. Express each `αᵢ` through the pair decomposition `(S, y) ↔ (F, x)`, where `S = F ∪ {x}`
   (`conditionalMean_indicator_count`, `pair_decompose_coord_count_div`).
2. Swap sums: `∑_{i} ∑_F` becomes `∑_F ∑_i`.
3. For each fiber `F`, the inner sum is `|F ∩ A_m| · T(F) + min{T(F), |A_m \ F|}`
   (`fiber_block_sum_identity`).
4. Normalize by `θN` using `slice_card_ratio` to convert the fiber sum to an average.
-/
lemma _root_.Slice.UniqueTester.sum_conditionalMean_block_identity
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (m : ℕ) (hm : m ≤ n)
    (N : ℕ) (hN : N = n - r + 1)
    (θ : ℝ) (hθ : θ = r / n) :
    let A_m := block n m hm
    (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) =
      (1 / (θ * N)) * avg (fun F : Slice n (r - 1) =>
        let K_cap_A := Finset.card (F.val ∩ A_m)
        let A_minus_K := Finset.card (A_m \ F.val)
        let T := fiberCount hr U F
        (K_cap_A : ℝ) * T + min T A_minus_K) := by
  -- Coordinates already in `F` contribute once for each accepted extension of `F`;
  -- coordinates outside `F` contribute through the accepted initial segment.

  intro A_m

  have hn_pos : 0 < n := by omega

  -- Every denominator equals `θ · |Slice n r|`, since `n · C(n-1, r-1) = r · C(n, r)`
  have h_denom_value :
      (∑ F : Slice n (r - 1), if (⟨0, hn_pos⟩ : Fin n) ∉ F.val then (1 : ℝ) else 0) =
      θ * (Fintype.card (Slice n r) : ℝ) := by
    -- The left side counts the slices containing `0`, which is `C(n-1, r-1)`
    have h_sum_eq : (∑ F : Slice n (r - 1), if (⟨0, hn_pos⟩ : Fin n) ∉ F.val then (1 : ℝ) else 0) =
        (Finset.card (Finset.filter (fun S : Slice n r => (⟨0, hn_pos⟩ : Fin n) ∈ S.val) Finset.univ) : ℝ) := by
      exact (card_filter_coord_all_via_fibers hr ⟨0, hn_pos⟩).symm

    rw [h_sum_eq]

    have h_card_eq : Finset.card (Finset.filter (fun S : Slice n r => (⟨0, hn_pos⟩ : Fin n) ∈ S.val) Finset.univ) =
        Nat.choose (n - 1) (r - 1) := by
      exact card_slices_containing hr ⟨0, hn_pos⟩

    rw [h_card_eq]

    have h_binom : (n : ℕ) * Nat.choose (n - 1) (r - 1) = r * Nat.choose n r := by
      have hn1 : 1 ≤ n := by omega
      rw [Probability.choose_mul_eq_of_pos hn1 hr, Nat.mul_comm]

    have : (Nat.choose (n - 1) (r - 1) : ℝ) = (r / n) * (Nat.choose n r : ℝ) := by
      have h_real : ((n : ℕ) : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) =
          (r : ℝ) * (Nat.choose n r : ℝ) := by
        exact mod_cast h_binom
      field_simp [hn_pos.ne'] at h_real ⊢
      linarith

    rw [this, slice_card_eq_choose, hθ]

  -- The denominators do not depend on the coordinate `i`
  have h_denom_const : ∀ i : Fin m,
      (∑ F : Slice n (r - 1), if Fin.castLE hm i ∉ F.val then (1 : ℝ) else 0) =
      θ * (Fintype.card (Slice n r) : ℝ) := by
    intro i
    have h_eq : (∑ F : Slice n (r - 1), if Fin.castLE hm i ∉ F.val then (1 : ℝ) else 0) =
        (∑ F : Slice n (r - 1), if (⟨0, hn_pos⟩ : Fin n) ∉ F.val then (1 : ℝ) else 0) := by
      simp_rw [← Finset.sum_filter, Finset.sum_const, Nat.smul_one_eq_cast]
      congr 1
      rw [card_fibers_not_containing (Fin.castLE hm i)]
      rw [card_fibers_not_containing ⟨0, hn_pos⟩]
    rw [h_eq, h_denom_value]

  -- Divide by the constant denominator
  have h_lhs_simplified :
      (∑ i : Fin m, (∑ F : Slice n (r - 1), if h : Fin.castLE hm i ∉ F.val then
          (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0)
        else 0) /
      (∑ F : Slice n (r - 1), if Fin.castLE hm i ∉ F.val then 1 else 0)) =
      (1 / (θ * Fintype.card (Slice n r))) * (∑ i : Fin m, ∑ F : Slice n (r - 1), if h : Fin.castLE hm i ∉ F.val then
          (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0)
        else 0) := by
    conv_lhs =>
      arg 2
      ext i
      arg 2
      rw [h_denom_const i]

    rw [← Finset.sum_div]
    rw [one_div, inv_mul_eq_div]

  -- Rewrite each conditional mean as a ratio of counts
  have h_cond_expand : ∀ i : Fin m,
      conditionalMean (indicator U) (Fin.castLE hm i) =
        (Finset.card (Finset.filter (fun S => Fin.castLE hm i ∈ S.val) U) : ℝ) /
        (Finset.card (Finset.filter (fun S : Slice n r => Fin.castLE hm i ∈ S.val) Finset.univ) : ℝ) := by
    intro i
    exact conditionalMean_indicator hr (Nat.le_of_lt hrn) U (Fin.castLE hm i)

  conv_lhs =>
    arg 2
    ext i
    rw [h_cond_expand i]


  -- Each numerator `|{S ∈ U : i ∈ S}|` as a fiber sum (`pair_decompose_coord_count_div`)

  have h_num_to_sum : ∀ i : Fin m,
      (Finset.card (Finset.filter (fun S => Fin.castLE hm i ∈ S.val) U) : ℝ) =
      (1 / (r : ℝ)) * ∑ F : Slice n (r - 1),
        ( (if Fin.castLE hm i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
        + (if h : Fin.castLE hm i ∉ F.val
           then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0)
           else 0) ) := by
    intro i
    exact pair_decompose_coord_count_div hr U (Fin.castLE hm i)

  have h_denom_to_sum : ∀ i : Fin m,
      (Finset.card (Finset.filter (fun S : Slice n r => Fin.castLE hm i ∈ S.val) Finset.univ) : ℝ) =
      ∑ F : Slice n (r - 1), if Fin.castLE hm i ∉ F.val then 1 else 0 := by
    intro i
    exact card_filter_coord_all_via_fibers hr (Fin.castLE hm i)

  conv_lhs =>
    arg 2
    ext i
    arg 1
    rw [h_num_to_sum i]

  conv_lhs =>
    arg 2
    ext i
    arg 2
    rw [h_denom_to_sum i]

  -- For each fiber `F`, the coordinates of `A_m` outside `F` contribute `min(T, |A_m \ F|)`
  have h_inner_sum : ∀ F : Slice n (r - 1),
      (∑ i : Fin m, if h : Fin.castLE hm i ∉ F.val then
          (if fiberMember hr F (Fin.castLE hm i) h ∈ U then (1 : ℝ) else 0)
        else 0) =
      let K_cap_A := Finset.card (F.val ∩ A_m)
      let A_minus_K := Finset.card (A_m \ F.val)
      let T := fiberCount hr U F
      (min T A_minus_K : ℝ) := by
    intro F
    exact fiber_block_min_formula hr U hU_compressed m hm F

  -- Assemble: factor out `1/r` and the constant denominator, swap sums, apply
  -- `fiber_block_sum_identity`, and normalize

  have h_to_avg : (1 / (θ * N)) * avg (fun F : Slice n (r - 1) =>
      let K_cap_A := Finset.card (F.val ∩ A_m)
      let A_minus_K := Finset.card (A_m \ F.val)
      let T := fiberCount hr U F
      (K_cap_A : ℝ) * T + min T A_minus_K) = (1 / (θ * N)) * avg (fun F : Slice n (r - 1) =>
        (Finset.card (F.val ∩ A_m) : ℝ) * fiberCount hr U F + (min (fiberCount hr U F) (Finset.card (A_m \ F.val)) : ℝ)) := by
    congr 1
    congr 1
    ext F
    simp [Nat.cast_min]

  rw [h_to_avg]


  -- Factor out `1/r` and use the constant denominator
  have h_factor : ∀ i : Fin m,
      ((1 / (r : ℝ)) * ∑ F : Slice n (r - 1),
        ((if Fin.castLE hm i ∈ F.val then (fiberCount hr U F : ℝ) else 0) +
         (if h : Fin.castLE hm i ∉ F.val then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0) else 0))) /
      (∑ F : Slice n (r - 1), if Fin.castLE hm i ∉ F.val then 1 else 0) =
      (1 / (r : ℝ)) * (∑ F : Slice n (r - 1),
        ((if Fin.castLE hm i ∈ F.val then (fiberCount hr U F : ℝ) else 0) +
         (if h : Fin.castLE hm i ∉ F.val then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0) else 0))) /
      (θ * (Fintype.card (Slice n r) : ℝ)) := by
    intro i
    rw [h_denom_const i]

  conv_lhs =>
    arg 2
    ext i
    rw [h_factor i]

  rw [← Finset.sum_div]

  have h_mul_sum : ∑ i : Fin m, (1 / (r : ℝ)) * (∑ F : Slice n (r - 1),
      ((if Fin.castLE hm i ∈ F.val then (fiberCount hr U F : ℝ) else 0) +
       (if h : Fin.castLE hm i ∉ F.val then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0) else 0))) =
    (1 / (r : ℝ)) * (∑ i : Fin m, ∑ F : Slice n (r - 1),
      ((if Fin.castLE hm i ∈ F.val then (fiberCount hr U F : ℝ) else 0) +
       (if h : Fin.castLE hm i ∉ F.val then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0) else 0))) := by
    rw [← Finset.mul_sum]

  conv_lhs =>
    arg 1
    rw [h_mul_sum]

  -- Swap the nested sums
  have h_swap : (∑ i : Fin m, ∑ F : Slice n (r - 1),
      ((if Fin.castLE hm i ∈ F.val then (fiberCount hr U F : ℝ) else 0) +
       (if h : Fin.castLE hm i ∉ F.val then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0) else 0))) =
    (∑ F : Slice n (r - 1), ∑ i : Fin m,
      ((if Fin.castLE hm i ∈ F.val then (fiberCount hr U F : ℝ) else 0) +
       (if h : Fin.castLE hm i ∉ F.val then (if fiberMember hr F (Fin.castLE hm i) h ∈ U then 1 else 0) else 0))) := by
    rw [Finset.sum_comm]

  conv_lhs =>
    arg 1
    arg 2
    rw [h_swap]

  -- Apply `fiber_block_sum_identity` to each fiber `F`
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    ext F
    rw [fiber_block_sum_identity hr U hU_compressed m hm F]

  -- Convert to an average
  unfold avg
  -- `((1/r) · s) / (θ · |Ω_r|) = (1/(θN)) · (s / |Ω_{r-1}|)`, using `N = n - r + 1` and
  -- `r · |Ω_r| = N · |Ω_{r-1}|` (`slice_card_ratio`)
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hθ_ne : θ ≠ 0 := by
    rw [hθ]
    exact (div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hn_pos)).ne'
  have ha : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
    rw [slice_card_eq_choose]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt hrn)).ne'
  have hb : (Fintype.card (Slice n (r - 1)) : ℝ) ≠ 0 := by
    rw [slice_card_eq_choose]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : r - 1 ≤ n)).ne'
  have hcard : (r : ℝ) * Fintype.card (Slice n r) =
      (N : ℝ) * Fintype.card (Slice n (r - 1)) := by
    rw [hN, Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.le_of_lt hrn)]
    exact slice_card_ratio hr (Nat.le_of_lt hrn)
  have h_algebra := normalizeAdjacentSliceSum hr_ne hN_ne hθ_ne ha hb hcard

  rw [h_algebra]


end -- noncomputable section

end
end Slice
