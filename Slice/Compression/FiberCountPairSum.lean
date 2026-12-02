import Slice.Compression.ShiftFiberMember
import Slice.Fiber.Count
import Slice.Compression.Step

/-!
# Fiber counts on a moving pair of bases

The `(i,j)`-compression `compressStep i j hij U` of a family `U` of `m`-subsets of `Fin n` is
compared with `U` fiber by fiber: the fiber over an `(m-1)`-set `F` consists of the sets
`F ∪ {x}`, `x ∉ F`, and `fiberCount` counts those in the family. When exactly one of `i`, `j`
lies in `F`, the base `F` is paired with `F' = fiberBasePartner i j hij F ≠ F`, and members
`F ∪ {x}` and `F' ∪ {transportX x}` correspond.

## Main results

* `fiberCount_pair_sum`: compression preserves the sum of the counts over `F` and `F'`.
* `fiberMember_F_in_compressStep_simple`, `fiberMember_F'_in_compressStep`: membership in the
  compressed family for members of the two fibers.
* `fiberCount_compress_le_of_j_mem`, `fiberCount_compress_cross_bound`: if `j ∈ F` and `i ∉ F`,
  the compressed count over `F` is at most both original counts, over `F` and over `F'`.
* `fiberCount_pair_quadsum_le`: the quadratic contribution `a(N-a) + b(N-b)` of the pair does not
  increase.
-/

namespace Slice
open Probability
variable [DecidableEq (Fin n)]
/-- If `fiberBasePartner i j hij F ≠ F`, then exactly one of `i`, `j` lies in `F`: either
`j ∈ F ∧ i ∉ F` or `i ∈ F ∧ j ∉ F`. -/
lemma guard_of_fiberBasePartner_ne {i j : Fin n} (hij : i < j) {F : Slice n (m - 1)}
    (hmove : fiberBasePartner i j hij F ≠ F) :
    (j ∈ F.1 ∧ i ∉ F.1) ∨ (i ∈ F.1 ∧ j ∉ F.1) := by
  unfold fiberBasePartner at hmove
  by_cases h1 : j ∈ F.1 ∧ i ∉ F.1
  · exact Or.inl h1
  · by_cases h2 : i ∈ F.1 ∧ j ∉ F.1
    · exact Or.inr h2
    · exact absurd (by simp [h1, h2]) hmove

/-- If `F' = fiberBasePartner i j hij F ≠ F`, compression preserves the sum of the fiber counts
over `F` and `F'`.

The proof treats the two cases `j ∈ F, i ∉ F` and `i ∈ F, j ∉ F`. In each, the fiber members
`A(x) = F ∪ {x}` and `B(x) = F' ∪ {transportX x}` are paired, and the identity
`1_{A ∈ compressStep U} + 1_{B ∈ compressStep U} = 1_{A ∈ U} + 1_{B ∈ U}` is summed over `x`. -/
lemma fiberCount_pair_sum (hm : 0 < m) (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) (F : Slice n (m - 1))
    (hmove : fiberBasePartner i j hij F ≠ F) :
    fiberCount hm (compressStep i j hij U) F
      + fiberCount hm (compressStep i j hij U) (fiberBasePartner i j hij F)
      = fiberCount hm U F + fiberCount hm U (fiberBasePartner i j hij F) := by
  classical
  -- `F'` is the partner of `F`; by `fiberBasePartner_involutive` the partner of `F'` is `F`.
  let F' := fiberBasePartner i j hij F

  -- From hmove: F ≠ F', so at least one of the two guard conditions must hold.
  have hguard_F := guard_of_fiberBasePartner_ne hij hmove

  cases hguard_F with
  | inl hswap =>
      -- case `j ∈ F`, `i ∉ F`: then `F' = (F \ {j}) ∪ {i}`
      have hF'_val : (F' : Finset (Fin n)) = insert i (F.1.erase j) := by
        unfold F' fiberBasePartner
        simp [hswap]

      -- The guard fails on `F'` (it already contains `i`), so compression never
      -- moves sets out of that fibre.
      have hguard_F'_fails :
          ¬(j ∈ (F' : Finset (Fin n)) ∧ i ∉ (F' : Finset (Fin n))) := by
        rw [hF'_val]
        intro ⟨hj, hi⟩
        simp only [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact hi (Finset.mem_insert_self _ _)
        · have : False := by
            simp_all [Finset.mem_erase]
          exact this.elim


      have hshift_F_eq : Slice.shift i j hij F = F' := shift_eq_fiberBasePartner hij F hswap

      set CF :=
        (fiberChoices F).attach.filter fun x =>
          fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U with hCF_def
      set CF' :=
        (fiberChoices F').attach.filter fun x =>
          fiberMember hm F' x.1 (fiberChoices_witness F' x) ∈ compressStep i j hij U with hCF'_def
      set UF :=
        (fiberChoices F).attach.filter fun x =>
          fiberMember hm F x.1 (fiberChoices_witness F x) ∈ U with hUF_def
      set UF' :=
        (fiberChoices F').attach.filter fun x =>
          fiberMember hm F' x.1 (fiberChoices_witness F' x) ∈ U with hUF'_def

      have hgoal :
          CF.card + CF'.card = UF.card + UF'.card := by
        -- For each `x`, write `A(x) = F ∪ {x}` and `B(x) = F' ∪ {transportX x}`. Then
        --   `A(x) ∈ compressStep U ↔ A(x) ∈ U ∧ B(x) ∈ U` and
        --   `B(x) ∈ compressStep U ↔ A(x) ∈ U ∨ B(x) ∈ U`,
        -- so `1_{A ∈ compressStep U} + 1_{B ∈ compressStep U} = 1_{A ∈ U} + 1_{B ∈ U}`.
        -- Summing over `x`, through the bijection `x ↦ transportX x`, gives the count equality.

        have mem_compress_A : ∀ (x : {x // x ∈ fiberChoices F}),
          let A := fiberMember hm F x.1 (fiberChoices_witness F x)
          let B := fiberMember hm F' (transportX i j F x.1)
                     (by rw [← hshift_F_eq]
                         exact transportX_not_mem_shiftF hij F (fiberChoices_witness F x))
          A ∈ compressStep i j hij U ↔ (A ∈ U ∧ B ∈ U) := by
          intro x
          let A := fiberMember hm F x.1 (fiberChoices_witness F x)
          let B := fiberMember hm F' (transportX i j F x.1)
                     (by rw [← hshift_F_eq]
                         exact transportX_not_mem_shiftF hij F (fiberChoices_witness F x))
          show A ∈ compressStep i j hij U ↔ (A ∈ U ∧ B ∈ U)
          rw [mem_compressStep_iff]
          constructor
          · -- Forward: A ∈ compressStep U → A ∈ U ∧ B ∈ U
            intro h
            rcases h with ⟨T, hT, hshift⟩ | ⟨hA_in, hshift_A_in⟩
            · -- Image case: ∃ T ∈ U with shift T = A
              -- `j ∈ A`, so `A` is the only preimage of `A` under the shift
              have hA_contains_j : j ∈ (A : Finset (Fin n)) := by
                show j ∈ insert x.1 F.1
                simp [Finset.mem_insert]
                right
                exact hswap.1
              have : T = A := shift_eq_self_of_target_has_j hij T A hA_contains_j hshift
              subst this
              constructor
              · exact hT
              · have : Slice.shift i j hij A = B :=
                  shift_fiberMember_F_to_F' hm hij F hswap x.1
                    (fiberChoices_witness F x)
                rw [← this, hshift]
                exact hT
            · -- Filter case: A ∈ U ∧ shift A ∈ U
              constructor
              · exact hA_in
              · have : Slice.shift i j hij A = B :=
                  shift_fiberMember_F_to_F' hm hij F hswap x.1
                    (fiberChoices_witness F x)
                rw [this] at hshift_A_in
                exact hshift_A_in
          · -- Backward: A ∈ U ∧ B ∈ U → A ∈ compressStep U
            intro ⟨hA_in, hB_in⟩
            right
            constructor
            · exact hA_in
            · have : Slice.shift i j hij A = B :=
                shift_fiberMember_F_to_F' hm hij F hswap x.1
                  (fiberChoices_witness F x)
              rw [this]
              exact hB_in

        have mem_compress_B : ∀ (x : {x // x ∈ fiberChoices F}),
          let A := fiberMember hm F x.1 (fiberChoices_witness F x)
          let B := fiberMember hm F' (transportX i j F x.1)
                     (by rw [← hshift_F_eq]
                         exact transportX_not_mem_shiftF hij F (fiberChoices_witness F x))
          B ∈ compressStep i j hij U ↔ (A ∈ U ∨ B ∈ U) := by
          intro x
          let A := fiberMember hm F x.1 (fiberChoices_witness F x)
          let B := fiberMember hm F' (transportX i j F x.1)
                     (by rw [← hshift_F_eq]
                         exact transportX_not_mem_shiftF hij F (fiberChoices_witness F x))
          have hshift_A : Slice.shift i j hij A = B :=
            shift_fiberMember_F_to_F' hm hij F hswap x.1
              (fiberChoices_witness F x)
          have hshift_B : Slice.shift i j hij B = B := by
            apply shift_fiberMember_F'_fixed hm hij F hswap (transportX i j F x.1)

          show B ∈ compressStep i j hij U ↔ (A ∈ U ∨ B ∈ U)
          rw [mem_compressStep_iff]
          constructor
          · -- Forward: B ∈ compressStep U → A ∈ U ∨ B ∈ U
            intro h
            rcases h with ⟨T, hT, hshift_T⟩ | ⟨hB_in, _⟩
            · -- Image case: ∃ T ∈ U with shift T = B
              by_cases hxi : x.1 = i
              · -- case `x = i`: `A = B`
                -- `transportX i = j`, so `B = F' ∪ {j} = F ∪ {i} = A`
                have hA_eq_B : A = B := by
                  apply Subtype.ext
                  show insert x.1 F.1 = insert (transportX i j F x.1) F'.1
                  rw [hxi]
                  unfold transportX
                  simp [hswap]
                  rw [hF'_val]
                  simp [Finset.insert_comm]
                  rw [Finset.insert_eq_self.mpr hswap.1]
                rw [hA_eq_B]
                right
                -- `j ∈ B`, so `T = B`
                have hB_j : j ∈ (B : Finset (Fin n)) := by
                  show j ∈ insert (transportX i j F x.1) F'.1
                  rw [hxi]
                  unfold transportX
                  simp [hswap, Finset.mem_insert]
                have : T = B := shift_eq_self_of_target_has_j hij T B hB_j hshift_T
                rw [← this]
                exact hT
              · -- case `x ≠ i`: `transportX x = x`, so `i ∈ B` and `j ∉ B`
                have hB_i : i ∈ (B : Finset (Fin n)) := by
                  show i ∈ insert (transportX i j F x.1) F'.1
                  simp [Finset.mem_insert]
                  right
                  rw [hF'_val]
                  simp [Finset.mem_insert]
                have hB_j : j ∉ (B : Finset (Fin n)) := by
                  show j ∉ insert (transportX i j F x.1) F'.1
                  simp [Finset.mem_insert]
                  constructor
                  · intro h_contra
                    unfold transportX at h_contra
                    simp only [hswap] at h_contra
                    simp [hxi] at h_contra
                    -- Otherwise `j = x`, but `j ∈ F` and `x ∉ F`.
                    have hx_notin : x.1 ∉ F.1 := (fiberChoices_witness F x)
                    have : x.1 ∈ F.1 := h_contra ▸ hswap.1
                    exact hx_notin this
                  · rw [hF'_val]
                    simp [Finset.mem_insert, Finset.mem_erase, hswap.1]
                    exact (ne_of_lt hij).symm
                -- By `shift_to_F'_fiber_preimage`, either `T = B`, or `j ∈ T` and `i ∉ T`.
                have := shift_to_F'_fiber_preimage hij T B hshift_T
                rcases this with rfl | ⟨hT_j, hT_i, _⟩
                · -- case `T = B`
                  right
                  exact hT
                · -- otherwise `j ∈ T` and `i ∉ T`; then `T = A`, since both shift to `B`
                  left
                  have hA_j : j ∈ (A : Finset (Fin n)) := by
                    show j ∈ insert x.1 F.1
                    simp [Finset.mem_insert]
                    right
                    exact hswap.1
                  -- A has guard active since i ∉ A (x ≠ i and i ∉ F)
                  have hA_i : i ∉ (A : Finset (Fin n)) := by
                    show i ∉ insert x.1 F.1
                    simp [Finset.mem_insert, hswap.2]
                    exact Ne.symm hxi
                  -- `A \ {j} = T \ {j}`, hence `A = T`
                  have hshift_A_form : (Slice.shift i j hij A).1 = insert i (A.1.erase j) := by
                    unfold Slice.shift
                    simp [hA_j, hA_i]
                  have hshift_T_form : (Slice.shift i j hij T).1 = insert i (T.1.erase j) := by
                    unfold Slice.shift
                    simp [hT_j, hT_i]
                  have h_erase_eq : (A : Finset _).erase j = (T : Finset _).erase j := by
                    have h1 := congrArg Subtype.val hshift_A
                    have h2 := congrArg Subtype.val hshift_T
                    rw [hshift_A_form] at h1
                    rw [hshift_T_form] at h2
                    have h_eq : insert i (A.1.erase j) = insert i (T.1.erase j) := by
                      rw [h1, h2]
                    have hA_erase : i ∉ A.1.erase j := fun h => hA_i (Finset.mem_of_mem_erase h)
                    have hT_erase : i ∉ T.1.erase j := fun h => hT_i (Finset.mem_of_mem_erase h)
                    calc A.1.erase j = (insert i (A.1.erase j)).erase i := (Finset.erase_insert hA_erase).symm
                      _ = (insert i (T.1.erase j)).erase i := by rw [h_eq]
                      _ = T.1.erase j := Finset.erase_insert hT_erase
                  have hT_eq_A : T = A := by
                    apply Subtype.ext
                    exact Finset.eq_of_erase_eq_erase hT_j hA_j h_erase_eq.symm
                  rw [← hT_eq_A]
                  exact hT
            · -- Filter case: B ∈ U ∧ shift B ∈ U
              right
              exact hB_in
          · -- Backward: A ∈ U ∨ B ∈ U → B ∈ compressStep U
            intro h
            rcases h with hA_in | hB_in
            · -- A ∈ U: B appears in image since shift A = B
              left
              use A, hA_in, hshift_A
            · -- B ∈ U: B appears in filter since shift B = B
              right
              constructor
              · exact hB_in
              · rw [hshift_B]
                exact hB_in

        have bool_id := @bool_indicator_and_or_eq





        classical
        -- indicators of `A(x) ∈ compressStep U`, `A(x) ∈ U`, `B(x) ∈ compressStep U` and `B(x) ∈ U`
        let χA_comp : Fin n → ℕ :=
          fun x =>
            if hx : x ∈ fiberChoices F then
              let A :=
                fiberMember hm F x
                  ((mem_fiberChoices (F:=F) (x:=x)).1 hx)
              if hA : A ∈ compressStep i j hij U then 1 else 0
            else 0
        let χA_uncomp : Fin n → ℕ :=
          fun x =>
            if hx : x ∈ fiberChoices F then
              let A :=
                fiberMember hm F x
                  ((mem_fiberChoices (F:=F) (x:=x)).1 hx)
              if hA : A ∈ U then 1 else 0
            else 0
        let χB_comp : Fin n → ℕ :=
          fun x =>
            if hx : x ∈ fiberChoices F then
              let tx := transportX i j F x
              have htx_mem :
                  tx ∈ fiberChoices F' := by
                exact transportX_mem_fiberChoices_when_moving hij F hswap hx
              let B :=
                fiberMember hm F' tx
                  ((mem_fiberChoices (F:=F') (x:=tx)).1 htx_mem)
              if hB : B ∈ compressStep i j hij U then 1 else 0
            else 0
        let χB_uncomp : Fin n → ℕ :=
          fun x =>
            if hx : x ∈ fiberChoices F then
              let tx := transportX i j F x
              have htx_mem :
                  tx ∈ fiberChoices F' := by
                exact transportX_mem_fiberChoices_when_moving hij F hswap hx
              let B :=
                fiberMember hm F' tx
                  ((mem_fiberChoices (F:=F') (x:=tx)).1 htx_mem)
              if hB : B ∈ U then 1 else 0
            else 0
        -- `CF` and `UF` as sums of indicators over `Fin n`
        have hCF_sum : CF.card = ∑ x : Fin n, χA_comp x := by
          classical
          have h_attach :
              CF.card =
                ∑ x ∈ (fiberChoices F).attach,
                  (if
                        fiberMember hm F x.1
                          ((mem_fiberChoices (F:=F) (x:=x.1)).1
                            x.2)
                          ∈ compressStep i j hij U
                      then 1 else 0) := by
            convert
              Finset.card_filter
                (s := (fiberChoices F).attach)
                (p := fun x =>
                  fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U)

          have h_attach_chi :
              ∑ x ∈ (fiberChoices F).attach,
                (if
                      fiberMember hm F x.1
                        ((mem_fiberChoices (F:=F) (x:=x.1)).1
                          x.2)
                        ∈ compressStep i j hij U
                    then 1 else 0)
                =
                ∑ x ∈ (fiberChoices F).attach, χA_comp x.1 := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have hx' : x.1 ∈ fiberChoices F := x.2
              simp only [χA_comp, dite_eq_left hx']
              rfl

          have h_sum_over_choices :
              ∑ x ∈ (fiberChoices F).attach, χA_comp x.1
                = ∑ x ∈ fiberChoices F, χA_comp x := by
            simpa using
              (Finset.sum_attach
                (s := fiberChoices F)
                (f := fun x : Fin n => χA_comp x))

          -- extend the sum to all of `Fin n`; the complement contributes zero
          have h_univ :
              ∑ x ∈ fiberChoices F, χA_comp x
                = ∑ x : Fin n, χA_comp x := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F))]
            intro x _ hx_not
            simp only [χA_comp, dite_eq_right hx_not]

          exact
            (h_attach.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ)))

        have hUF_sum : UF.card = ∑ x : Fin n, χA_uncomp x := by
          classical
          -- The argument mirrors `hCF_sum`, replacing `compressStep` with `U`.
          have h_attach :
              UF.card =
                ∑ x ∈ (fiberChoices F).attach,
                  (if
                        fiberMember hm F x.1
                          ((mem_fiberChoices (F:=F) (x:=x.1)).1
                            x.2)
                          ∈ U
                      then 1 else 0) := by
            convert
              Finset.card_filter
                (s := (fiberChoices F).attach)
                (p := fun x =>
                  fiberMember hm F x.1 (fiberChoices_witness F x) ∈ U)

          have h_attach_chi :
              ∑ x ∈ (fiberChoices F).attach,
                (if
                      fiberMember hm F x.1
                        ((mem_fiberChoices (F:=F) (x:=x.1)).1
                          x.2)
                        ∈ U
                    then 1 else 0)
                =
                ∑ x ∈ (fiberChoices F).attach, χA_uncomp x.1 := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have hx' : x.1 ∈ fiberChoices F := x.2
              simp only [χA_uncomp, dite_eq_left hx']
              rfl

          have h_sum_over_choices :
              ∑ x ∈ (fiberChoices F).attach, χA_uncomp x.1
                = ∑ x ∈ fiberChoices F, χA_uncomp x := by
            simpa using
              (Finset.sum_attach
                (s := fiberChoices F)
                (f := fun x : Fin n => χA_uncomp x))

          have h_univ :
              ∑ x ∈ fiberChoices F, χA_uncomp x
                = ∑ x : Fin n, χA_uncomp x := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F))]
            intro x _ hx_not
            simp only [χA_uncomp, dite_eq_right hx_not]

          exact
            (h_attach.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ)))

        -- `CF'` and `UF'`, reindexed through `transportX`
        have hCF'_sum : CF'.card = ∑ x : Fin n, χB_comp x := by
          classical

          have h_attach :
              CF'.card =
                ∑ y ∈ (fiberChoices F').attach,
                  (if
                      fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ compressStep i j hij U
                    then 1 else 0) := by
            convert
              Finset.card_filter
                (s := (fiberChoices F').attach)
                (p := fun y =>
                  fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ compressStep i j hij U)

          have h_reindex :
              ∑ y ∈ (fiberChoices F').attach,
                (if
                    fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ compressStep i j hij U
                  then 1 else 0)
                =
                ∑ x ∈ (fiberChoices F).attach,
                  (if
                      fiberMember hm F' (transportX i j F x.1)
                        ((mem_fiberChoices (F:=F') (x:=transportX i j F x.1)).1
                          (transportX_mem_fiberChoices_when_moving hij F hswap x.2))
                        ∈ compressStep i j hij U
                    then 1 else 0) := by
            symm
            refine Finset.sum_equiv (transportX_equiv_fiberChoices hij F hswap) ?_ ?_
            · intro x
              simp only [Finset.mem_attach]
            · intro x _
              rfl

          have h_attach_chi :
              ∑ x ∈ (fiberChoices F).attach,
                (if
                    fiberMember hm F' (transportX i j F x.1)
                      ((mem_fiberChoices (F:=F') (x:=transportX i j F x.1)).1
                        (transportX_mem_fiberChoices_when_moving hij F hswap x.2))
                      ∈ compressStep i j hij U
                  then 1 else 0)
                =
                ∑ x ∈ (fiberChoices F).attach, χB_comp x.1 := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hx' : x.1 ∈ fiberChoices F := x.2
            simp only [χB_comp, dite_eq_left hx']
            rfl

          have h_sum_over_choices :
              ∑ x ∈ (fiberChoices F).attach, χB_comp x.1
                = ∑ x ∈ fiberChoices F, χB_comp x := by
            simpa using
              (Finset.sum_attach
                (s := fiberChoices F)
                (f := fun x : Fin n => χB_comp x))

          have h_univ :
              ∑ x ∈ fiberChoices F, χB_comp x
                = ∑ x : Fin n, χB_comp x := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F))]
            intro x _ hx_not
            simp only [χB_comp, dite_eq_right hx_not]

          exact
            (h_attach.trans (h_reindex.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ))))

        have hUF'_sum : UF'.card = ∑ x : Fin n, χB_uncomp x := by
          classical
          have h_attach :
              UF'.card =
                ∑ y ∈ (fiberChoices F').attach,
                  (if
                      fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U
                    then 1 else 0) := by
            convert
              Finset.card_filter
                (s := (fiberChoices F').attach)
                (p := fun y =>
                  fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U)

          have h_reindex :
              ∑ y ∈ (fiberChoices F').attach,
                (if
                    fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U
                  then 1 else 0)
                =
                ∑ x ∈ (fiberChoices F).attach,
                  (if
                      fiberMember hm F' (transportX i j F x.1)
                        ((mem_fiberChoices (F:=F') (x:=transportX i j F x.1)).1
                          (transportX_mem_fiberChoices_when_moving hij F hswap x.2))
                        ∈ U
                    then 1 else 0) := by
            symm
            refine Finset.sum_equiv (transportX_equiv_fiberChoices hij F hswap) ?_ ?_
            · intro x
              simp only [Finset.mem_attach]
            · intro x _
              rfl

          have h_attach_chi :
              ∑ x ∈ (fiberChoices F).attach,
                (if
                    fiberMember hm F' (transportX i j F x.1)
                      ((mem_fiberChoices (F:=F') (x:=transportX i j F x.1)).1
                        (transportX_mem_fiberChoices_when_moving hij F hswap x.2))
                      ∈ U
                  then 1 else 0)
                =
                ∑ x ∈ (fiberChoices F).attach, χB_uncomp x.1 := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hx' : x.1 ∈ fiberChoices F := x.2
            simp only [χB_uncomp, dite_eq_left hx']
            rfl

          have h_sum_over_choices :
              ∑ x ∈ (fiberChoices F).attach, χB_uncomp x.1
                = ∑ x ∈ fiberChoices F, χB_uncomp x := by
            simpa using
              (Finset.sum_attach
                (s := fiberChoices F)
                (f := fun x : Fin n => χB_uncomp x))

          have h_univ :
              ∑ x ∈ fiberChoices F, χB_uncomp x
                = ∑ x : Fin n, χB_uncomp x := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F))]
            intro x _ hx_not
            simp only [χB_uncomp, dite_eq_right hx_not]

          exact
            (h_attach.trans (h_reindex.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ))))

        -- pointwise indicator identity
        have pointwise_id : ∀ x : Fin n,
            χA_comp x + χB_comp x = χA_uncomp x + χB_uncomp x := by
          intro x
          by_cases hx : x ∈ fiberChoices F
          · -- case `x ∈ fiberChoices F`
            simp only [χA_comp, χA_uncomp, χB_comp, χB_uncomp, dite_eq_left hx]

            set A := fiberMember hm F x ((mem_fiberChoices (F:=F) (x:=x)).1 hx) with hA_def
            set htx_mem : transportX i j F x ∈ fiberChoices F' :=
              transportX_mem_fiberChoices_when_moving hij F hswap hx with htx_mem_def
            set B := fiberMember hm F' (transportX i j F x)
              ((mem_fiberChoices (F:=F') (x:=transportX i j F x)).1 htx_mem) with hB_def

            have hA_iff : A ∈ compressStep i j hij U ↔ (A ∈ U ∧ B ∈ U) := by
              exact mem_compress_A ⟨x, hx⟩
            have hB_iff : B ∈ compressStep i j hij U ↔ (A ∈ U ∨ B ∈ U) := by
              exact mem_compress_B ⟨x, hx⟩

            -- `(p ∧ q) + (p ∨ q) = p + q` as `0`/`1` values.
            simp_rw [hA_iff, hB_iff]
            exact bool_id (A ∈ U) (B ∈ U)

          · -- case `x ∉ fiberChoices F`: all indicators are 0
            simp only [χA_comp, χA_uncomp, χB_comp, χB_uncomp, dite_eq_right hx]

        calc CF.card + CF'.card
          _ = (∑ x : Fin n, χA_comp x) + (∑ x : Fin n, χB_comp x) := by
              rw [hCF_sum, hCF'_sum]
          _ = ∑ x : Fin n, (χA_comp x + χB_comp x) := by
              rw [Finset.sum_add_distrib]
          _ = ∑ x : Fin n, (χA_uncomp x + χB_uncomp x) := by
              congr 1
              ext x
              exact pointwise_id x
          _ = (∑ x : Fin n, χA_uncomp x) + (∑ x : Fin n, χB_uncomp x) := by
              rw [Finset.sum_add_distrib]
          _ = UF.card + UF'.card := by
              rw [← hUF_sum, ← hUF'_sum]

      show fiberCount hm (compressStep i j hij U) F + fiberCount hm (compressStep i j hij U) F' =
           fiberCount hm U F + fiberCount hm U F'
      unfold fiberCount
      rw [← hCF_def, ← hCF'_def, ← hUF_def, ← hUF'_def]
      exact hgoal
  | inr hswap =>
      -- case `i ∈ F`, `j ∉ F`: then `j ∈ F'`, `i ∉ F'` and `fiberBasePartner F' = F`

      have hswap' : j ∈ (F' : Finset _) ∧ i ∉ (F' : Finset _) := by
        unfold F' fiberBasePartner
        simp only [hswap]
        constructor
        · simp
        · simp [hswap]
          intro heq
          have : i < j := hij
          exact (ne_of_lt this) heq

      have h_invol : fiberBasePartner i j hij F' = F := by
        have := fiberBasePartner_involutive (n:=n) (m:=m) i j hij
        unfold Function.Involutive at this
        exact this F


      -- As in the first case, with the roles of `F` and `F'` swapped.
      calc fiberCount hm (compressStep i j hij U) F + fiberCount hm (compressStep i j hij U) F'
        _ = fiberCount hm (compressStep i j hij U) F' + fiberCount hm (compressStep i j hij U) F := by
          ring
        _ = fiberCount hm (compressStep i j hij U) F' +
            fiberCount hm (compressStep i j hij U) (fiberBasePartner i j hij F') := by
          rw [h_invol]
        _ = fiberCount hm U F' + fiberCount hm U (fiberBasePartner i j hij F') := by

          -- `fiberBasePartner F' = F ≠ F'`.
          have hmove' : fiberBasePartner i j hij F' ≠ F' := by
            intro h_contra
            rw [h_invol] at h_contra
            have : fiberBasePartner i j hij F = F := by
              unfold F' at h_contra
              exact h_contra.symm
            exact hmove this

          have hshift_F'_eq : Slice.shift i j hij F' = fiberBasePartner i j hij F' :=
            shift_eq_fiberBasePartner hij F' hswap'

          set CF'_inr :=
            (fiberChoices F').attach.filter fun x =>
              fiberMember hm F' x.1 (fiberChoices_witness F' x) ∈ compressStep i j hij U with hCF'_def_inr
          set CF_inr :=
            (fiberChoices F).attach.filter fun x =>
              fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U with hCF_def_inr
          set UF'_inr :=
            (fiberChoices F').attach.filter fun x =>
              fiberMember hm F' x.1 (fiberChoices_witness F' x) ∈ U with hUF'_def_inr
          set UF_inr :=
            (fiberChoices F).attach.filter fun x =>
              fiberMember hm F x.1 (fiberChoices_witness F x) ∈ U with hUF_def_inr

          have hgoal_inr : CF'_inr.card + CF_inr.card = UF'_inr.card + UF_inr.card := by

            have mem_compress_A_inr : ∀ (x : {x // x ∈ fiberChoices F'}),
              let A' := fiberMember hm F' x.1 (fiberChoices_witness F' x)
              let B' := fiberMember hm F (transportX i j F' x.1)
                          (by rw [← h_invol, ← hshift_F'_eq]
                              exact transportX_not_mem_shiftF hij F' (fiberChoices_witness F' x))
              A' ∈ compressStep i j hij U ↔ (A' ∈ U ∧ B' ∈ U) := by
              intro x
              let A' := fiberMember hm F' x.1 (fiberChoices_witness F' x)
              let B' := fiberMember hm F (transportX i j F' x.1)
                          (by rw [← h_invol, ← hshift_F'_eq]
                              exact transportX_not_mem_shiftF hij F' (fiberChoices_witness F' x))
              have hshift_A' : Slice.shift i j hij A' = B' := by
                -- `shift_fiberMember_F_to_F'` on the base `F'`, whose partner is `F` by `h_invol`.
                classical
                have hx_not :
                    x.1 ∉ (F' : Finset (Fin n)) :=
                  (fiberChoices_witness F' x)
                have h :=
                  shift_fiberMember_F_to_F'
                    (hm:=hm) (i:=i) (j:=j) (hij:=hij)
                    (F:=F') hswap' x.1 hx_not
                simpa [A', B', h_invol, hshift_F'_eq] using h
              have hshift_B' : Slice.shift i j hij B' = B' := by
                -- `shift_fiberMember_F'_fixed` on the base `F'`, whose partner is `F`.
                classical
                have h := shift_fiberMember_F'_fixed hm hij F' hswap' (transportX i j F' x.1)
                  (by rw [← hshift_F'_eq]
                      exact transportX_not_mem_shiftF hij F' (fiberChoices_witness F' x))
                simpa [B', h_invol] using h

              show A' ∈ compressStep i j hij U ↔ (A' ∈ U ∧ B' ∈ U)
              rw [mem_compressStep_iff]
              constructor
              · -- Forward: A' ∈ compressStep → A' ∈ U ∧ B' ∈ U
                intro h
                rcases h with ⟨T, hT, hshift_T⟩ | ⟨hA'_in, hshift_A'_in⟩
                · -- Image case: ∃ T with shift T = A'
                  -- `j ∈ A'`, so `T = A'`
                  have hA'_j : j ∈ (A' : Finset (Fin n)) := by
                    show j ∈ insert x.1 (F' : Finset (Fin n))
                    simp [Finset.mem_insert]
                    right
                    exact hswap'.1
                  have hT_eq_A' : T = A' := shift_eq_self_of_target_has_j hij T A' hA'_j hshift_T
                  rw [hT_eq_A'] at hT
                  have hshift_A'_eq : Slice.shift i j hij A' = A' := by
                    calc Slice.shift i j hij A'
                      _ = Slice.shift i j hij T := by rw [hT_eq_A']
                      _ = A' := hshift_T
                  have hB'_eq_A' : B' = A' := by
                    rw [← hshift_A', hshift_A'_eq]
                  constructor
                  · exact hT
                  · rw [hB'_eq_A']
                    exact hT
                · -- Filter case: A' ∈ U ∧ shift A' ∈ U
                  rw [hshift_A'] at hshift_A'_in
                  exact ⟨hA'_in, hshift_A'_in⟩
              · -- Backward: A' ∈ U ∧ B' ∈ U → A' ∈ compressStep
                intro ⟨hA'_in, hB'_in⟩
                right
                constructor
                · exact hA'_in
                · rw [hshift_A']
                  exact hB'_in

            have mem_compress_B_inr : ∀ (x : {x // x ∈ fiberChoices F'}),
              let A' := fiberMember hm F' x.1 (fiberChoices_witness F' x)
              let B' := fiberMember hm F (transportX i j F' x.1)
                          (by rw [← h_invol, ← hshift_F'_eq]
                              exact transportX_not_mem_shiftF hij F' (fiberChoices_witness F' x))
              B' ∈ compressStep i j hij U ↔ (A' ∈ U ∨ B' ∈ U) := by
              intro x
              let A' := fiberMember hm F' x.1 (fiberChoices_witness F' x)
              let B' := fiberMember hm F (transportX i j F' x.1)
                          (by rw [← h_invol, ← hshift_F'_eq]
                              exact transportX_not_mem_shiftF hij F' (fiberChoices_witness F' x))
              have hshift_A' : Slice.shift i j hij A' = B' := by
                -- `shift_fiberMember_F_to_F'` on the base `F'`
                classical
                have hx_not :
                    x.1 ∉ (F' : Finset (Fin n)) :=
                  (fiberChoices_witness F' x)
                have h :=
                  shift_fiberMember_F_to_F'
                    (hm:=hm) (i:=i) (j:=j) (hij:=hij)
                    (F:=F') hswap' x.1 hx_not
                simpa [A', B', h_invol, hshift_F'_eq] using h
              have hshift_B' : Slice.shift i j hij B' = B' := by
                -- `shift_fiberMember_F'_fixed` on the base `F'`
                classical
                have hx_not :
                    transportX i j F' x.1
                      ∉ (fiberBasePartner i j hij F' : Finset (Fin n)) := by
                  have := transportX_not_mem_shiftF hij F'
                      (fiberChoices_witness F' x)
                  simpa [hshift_F'_eq, h_invol] using this
                have h :=
                  shift_fiberMember_F'_fixed
                    (hm:=hm) (i:=i) (j:=j) (hij:=hij)
                    (F:=F') hswap' (transportX i j F' x.1) hx_not
                simpa [B', h_invol] using h

              -- `F = (F' \ {j}) ∪ {i}`.
              have hF_val : (F : Finset (Fin n)) = insert i (F'.1.erase j) := by
                rw [← h_invol]
                unfold fiberBasePartner
                simp [hswap']

              show B' ∈ compressStep i j hij U ↔ (A' ∈ U ∨ B' ∈ U)
              rw [mem_compressStep_iff]
              constructor
              · -- Forward: B' ∈ compressStep U → A' ∈ U ∨ B' ∈ U
                intro h
                rcases h with ⟨T, hT, hshift_T⟩ | ⟨hB'_in, _⟩
                · -- Image case: ∃ T ∈ U with shift T = B'
                  by_cases hxi : x.1 = i
                  · -- Case `x = i`: `A' = B'`.
                    have hA'_eq_B' : A' = B' := by
                      apply Subtype.ext
                      show insert x.1 (F' : Finset (Fin n)) = insert (transportX i j F' x.1) (F : Finset (Fin n))
                      rw [hxi]
                      unfold transportX
                      simp [hswap']
                      rw [hF_val]
                      simp [Finset.insert_comm]
                      rw [Finset.insert_eq_self.mpr hswap'.1]
                    rw [hA'_eq_B']
                    right
                    -- `j ∈ B'`, so `T = B'`
                    have hB'_j : j ∈ (B' : Finset (Fin n)) := by
                      show j ∈ insert (transportX i j F' x.1) (F : Finset (Fin n))
                      rw [hxi]
                      unfold transportX
                      simp [hswap', Finset.mem_insert]
                    have : T = B' := shift_eq_self_of_target_has_j hij T B' hB'_j hshift_T
                    rw [← this]
                    exact hT
                  · -- case `x ≠ i`: `transportX x = x`, so `i ∈ B'` and `j ∉ B'`
                    have hB'_i : i ∈ (B' : Finset (Fin n)) := by
                      show i ∈ insert (transportX i j F' x.1) (F : Finset (Fin n))
                      simp [Finset.mem_insert]
                      right
                      rw [hF_val]
                      simp [Finset.mem_insert]
                    have hB'_j : j ∉ (B' : Finset (Fin n)) := by
                      show j ∉ insert (transportX i j F' x.1) (F : Finset (Fin n))
                      simp [Finset.mem_insert]
                      constructor
                      · intro h_contra
                        unfold transportX at h_contra
                        simp only [hswap'] at h_contra
                        simp [hxi] at h_contra
                        have hx_notin : x.1 ∉ F'.1 := (fiberChoices_witness F' x)
                        have : x.1 ∈ F'.1 := h_contra ▸ hswap'.1
                        exact hx_notin this
                      · rw [hF_val]
                        simp [Finset.mem_insert, Finset.mem_erase, hswap'.1]
                        exact (ne_of_lt hij).symm
                    have := shift_to_F'_fiber_preimage hij T B' hshift_T
                    rcases this with rfl | ⟨hT_j, hT_i, _⟩
                    · right; exact hT
                    · -- otherwise `T` lies over `F'` with the guard active, so `T = A'`
                      left
                      have hA'_j : j ∈ (A' : Finset (Fin n)) := by
                        show j ∈ insert x.1 (F' : Finset (Fin n))
                        simp [Finset.mem_insert]
                        right
                        exact hswap'.1
                      have hA'_i : i ∉ (A' : Finset (Fin n)) := by
                        show i ∉ insert x.1 (F' : Finset (Fin n))
                        simp [Finset.mem_insert, hswap'.2]
                        exact Ne.symm hxi
                      have hshift_A'_form : (Slice.shift i j hij A').1 = insert i (A'.1.erase j) := by
                        unfold Slice.shift
                        simp [hA'_j, hA'_i]
                      have hshift_T_form : (Slice.shift i j hij T).1 = insert i (T.1.erase j) := by
                        unfold Slice.shift
                        simp [hT_j, hT_i]
                      have h_erase_eq : (A' : Finset _).erase j = (T : Finset _).erase j := by
                        have h1 := congrArg Subtype.val hshift_A'
                        have h2 := congrArg Subtype.val hshift_T
                        rw [hshift_A'_form] at h1
                        rw [hshift_T_form] at h2
                        have h_eq : insert i (A'.1.erase j) = insert i (T.1.erase j) := by
                          rw [h1, h2]
                        have hA'_erase : i ∉ A'.1.erase j := fun h => hA'_i (Finset.mem_of_mem_erase h)
                        have hT_erase : i ∉ T.1.erase j := fun h => hT_i (Finset.mem_of_mem_erase h)
                        calc A'.1.erase j = (insert i (A'.1.erase j)).erase i := (Finset.erase_insert hA'_erase).symm
                          _ = (insert i (T.1.erase j)).erase i := by rw [h_eq]
                          _ = T.1.erase j := Finset.erase_insert hT_erase
                      have hT_eq_A' : T = A' := by
                        apply Subtype.ext
                        exact Finset.eq_of_erase_eq_erase hT_j hA'_j h_erase_eq.symm
                      rw [← hT_eq_A']
                      exact hT
                · -- Filter case: B' ∈ U ∧ shift B' ∈ U
                  right; exact hB'_in
              · -- Backward: A' ∈ U ∨ B' ∈ U → B' ∈ compressStep U
                intro h
                rcases h with hA'_in | hB'_in
                · -- A' ∈ U: B' appears in image since shift A' = B'
                  left
                  use A', hA'_in, hshift_A'
                · -- B' ∈ U: B' appears in filter since shift B' = B'
                  right
                  constructor
                  · exact hB'_in
                  · rw [hshift_B']
                    exact hB'_in

            -- Count both fibers as sums of indicators over `Fin n` and compare them pointwise,
            -- as in the first case.
            -- `CF'_inr` and `UF'_inr` as sums of indicators over `Fin n`
            let χA'_comp (x : Fin n) : ℕ :=
              if hx : x ∈ fiberChoices F' then
                if fiberMember hm F' x ((mem_fiberChoices (F:=F') (x:=x)).1 hx)
                   ∈ compressStep i j hij U then 1 else 0
              else 0
            let χA'_uncomp (x : Fin n) : ℕ :=
              if hx : x ∈ fiberChoices F' then
                if fiberMember hm F' x ((mem_fiberChoices (F:=F') (x:=x)).1 hx) ∈ U then 1 else 0
              else 0

            have hCF'_sum : CF'_inr.card = ∑ x : Fin n, χA'_comp x := by
              have h_attach :
                  CF'_inr.card =
                    ∑ y ∈ (fiberChoices F').attach,
                      (if
                          fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ compressStep i j hij U
                        then 1 else 0) := by
                convert Finset.card_filter
                  (s := (fiberChoices F').attach)
                  (p := fun y =>
                    fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ compressStep i j hij U) using 1

              have h_attach_chi :
                  ∑ y ∈ (fiberChoices F').attach,
                    (if
                        fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ compressStep i j hij U
                      then 1 else 0)
                    =
                    ∑ x ∈ (fiberChoices F').attach, χA'_comp x.1 := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                have hx' : x.1 ∈ fiberChoices F' := x.2
                simp only [χA'_comp, dite_eq_left hx']

              have h_sum_over_choices :
                  ∑ x ∈ (fiberChoices F').attach, χA'_comp x.1
                    = ∑ x ∈ fiberChoices F', χA'_comp x := by
                simpa using
                  (Finset.sum_attach
                    (s := fiberChoices F')
                    (f := fun x : Fin n => χA'_comp x))

              have h_univ :
                  ∑ x ∈ fiberChoices F', χA'_comp x
                    = ∑ x : Fin n, χA'_comp x := by
                symm
                rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F'))]
                intro x _ hx_not
                simp only [χA'_comp, dite_eq_right hx_not]

              exact
                (h_attach.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ)))

            have hUF'_sum : UF'_inr.card = ∑ x : Fin n, χA'_uncomp x := by
              have h_attach :
                  UF'_inr.card =
                    ∑ y ∈ (fiberChoices F').attach,
                      (if
                          fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U
                        then 1 else 0) := by
                convert Finset.card_filter
                  (s := (fiberChoices F').attach)
                  (p := fun y =>
                    fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U) using 1

              have h_attach_chi :
                  ∑ y ∈ (fiberChoices F').attach,
                    (if
                        fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U
                      then 1 else 0)
                    =
                    ∑ x ∈ (fiberChoices F').attach, χA'_uncomp x.1 := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                have hx' : x.1 ∈ fiberChoices F' := x.2
                simp only [χA'_uncomp, dite_eq_left hx']

              have h_sum_over_choices :
                  ∑ x ∈ (fiberChoices F').attach, χA'_uncomp x.1
                    = ∑ x ∈ fiberChoices F', χA'_uncomp x := by
                simpa using
                  (Finset.sum_attach
                    (s := fiberChoices F')
                    (f := fun x : Fin n => χA'_uncomp x))

              have h_univ :
                  ∑ x ∈ fiberChoices F', χA'_uncomp x
                    = ∑ x : Fin n, χA'_uncomp x := by
                symm
                rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F'))]
                intro x _ hx_not
                simp only [χA'_uncomp, dite_eq_right hx_not]

              exact
                (h_attach.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ)))

            -- `CF_inr` and `UF_inr`, reindexed through `transportX`
            let χB'_comp (x : Fin n) : ℕ :=
              if hx : x ∈ fiberChoices F' then
                let htx_mem : transportX i j F' x ∈ fiberChoices F :=
                  by convert transportX_mem_fiberChoices_when_moving hij F' hswap' hx using 2
                     exact h_invol.symm
                if fiberMember hm F (transportX i j F' x)
                     ((mem_fiberChoices (F:=F) (x:=transportX i j F' x)).1 htx_mem)
                   ∈ compressStep i j hij U then 1 else 0
              else 0
            let χB'_uncomp (x : Fin n) : ℕ :=
              if hx : x ∈ fiberChoices F' then
                let htx_mem : transportX i j F' x ∈ fiberChoices F :=
                  by convert transportX_mem_fiberChoices_when_moving hij F' hswap' hx using 2
                     exact h_invol.symm
                if fiberMember hm F (transportX i j F' x)
                     ((mem_fiberChoices (F:=F) (x:=transportX i j F' x)).1 htx_mem) ∈ U then 1 else 0
              else 0

            have h_reindex_comp : CF_inr.card = ∑ x : Fin n, χB'_comp x := by
              classical
              have h_attach :
                  CF_inr.card =
                    ∑ y ∈ (fiberChoices F).attach,
                      (if
                          fiberMember hm F y.1 (fiberChoices_witness F y) ∈ compressStep i j hij U
                        then 1 else 0) := by
                convert Finset.card_filter
                  (s := (fiberChoices F).attach)
                  (p := fun y =>
                    fiberMember hm F y.1 (fiberChoices_witness F y) ∈ compressStep i j hij U) using 1

              have h_reindex :
                  ∑ y ∈ (fiberChoices F).attach,
                    (if
                        fiberMember hm F y.1 (fiberChoices_witness F y) ∈ compressStep i j hij U
                      then 1 else 0)
                    =
                    ∑ x ∈ (fiberChoices F').attach,
                      (if
                          fiberMember hm F (transportX i j F' x.1)
                            ((mem_fiberChoices (F:=F) (x:=transportX i j F' x.1)).1
                              (h_invol ▸ transportX_mem_fiberChoices_when_moving hij F' hswap' x.2))
                            ∈ compressStep i j hij U
                        then 1 else 0) :=
                sum_fiberChoices_transportX_reindex hm hij F F' hswap' h_invol (compressStep i j hij U)

              have h_attach_chi :
                  ∑ x ∈ (fiberChoices F').attach,
                    (if
                        fiberMember hm F (transportX i j F' x.1)
                          ((mem_fiberChoices (F:=F) (x:=transportX i j F' x.1)).1
                            (h_invol ▸ transportX_mem_fiberChoices_when_moving hij F' hswap' x.2))
                          ∈ compressStep i j hij U
                      then 1 else 0)
                    =
                    ∑ x ∈ (fiberChoices F').attach, χB'_comp x.1 := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                have hx' : x.1 ∈ fiberChoices F' := x.2
                simp only [χB'_comp, dite_eq_left hx']

              have h_sum_over_choices :
                  ∑ x ∈ (fiberChoices F').attach, χB'_comp x.1
                    = ∑ x ∈ fiberChoices F', χB'_comp x := by
                simpa using
                  (Finset.sum_attach
                    (s := fiberChoices F')
                    (f := fun x : Fin n => χB'_comp x))

              have h_univ :
                  ∑ x ∈ fiberChoices F', χB'_comp x
                    = ∑ x : Fin n, χB'_comp x := by
                symm
                rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F'))]
                intro x _ hx_not
                simp only [χB'_comp, dite_eq_right hx_not]

              exact
                (h_attach.trans (h_reindex.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ))))

            have h_reindex_uncomp : UF_inr.card = ∑ x : Fin n, χB'_uncomp x := by
              classical
              have h_attach :
                  UF_inr.card =
                    ∑ y ∈ (fiberChoices F).attach,
                      (if
                          fiberMember hm F y.1 (fiberChoices_witness F y) ∈ U
                        then 1 else 0) := by
                convert Finset.card_filter
                  (s := (fiberChoices F).attach)
                  (p := fun y =>
                    fiberMember hm F y.1 (fiberChoices_witness F y) ∈ U) using 1

              have h_reindex :
                  ∑ y ∈ (fiberChoices F).attach,
                    (if
                        fiberMember hm F y.1 (fiberChoices_witness F y) ∈ U
                      then 1 else 0)
                    =
                    ∑ x ∈ (fiberChoices F').attach,
                      (if
                          fiberMember hm F (transportX i j F' x.1)
                            ((mem_fiberChoices (F:=F) (x:=transportX i j F' x.1)).1
                              (h_invol ▸ transportX_mem_fiberChoices_when_moving hij F' hswap' x.2))
                            ∈ U
                        then 1 else 0) :=
                sum_fiberChoices_transportX_reindex hm hij F F' hswap' h_invol U

              have h_attach_chi :
                  ∑ x ∈ (fiberChoices F').attach,
                    (if
                        fiberMember hm F (transportX i j F' x.1)
                          ((mem_fiberChoices (F:=F) (x:=transportX i j F' x.1)).1
                            (h_invol ▸ transportX_mem_fiberChoices_when_moving hij F' hswap' x.2))
                          ∈ U
                      then 1 else 0)
                    =
                    ∑ x ∈ (fiberChoices F').attach, χB'_uncomp x.1 := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                have hx' : x.1 ∈ fiberChoices F' := x.2
                simp only [χB'_uncomp, dite_eq_left hx']

              have h_sum_over_choices :
                  ∑ x ∈ (fiberChoices F').attach, χB'_uncomp x.1
                    = ∑ x ∈ fiberChoices F', χB'_uncomp x := by
                simpa using
                  (Finset.sum_attach
                    (s := fiberChoices F')
                    (f := fun x : Fin n => χB'_uncomp x))

              have h_univ :
                  ∑ x ∈ fiberChoices F', χB'_uncomp x
                    = ∑ x : Fin n, χB'_uncomp x := by
                symm
                rw [← Finset.sum_subset (Finset.subset_univ (fiberChoices F'))]
                intro x _ hx_not
                simp only [χB'_uncomp, dite_eq_right hx_not]

              exact
                (h_attach.trans (h_reindex.trans (h_attach_chi.trans (h_sum_over_choices.trans h_univ))))

            -- pointwise indicator identity
            have pointwise_id : ∀ x : Fin n,
                χA'_comp x + χB'_comp x = χA'_uncomp x + χB'_uncomp x := by
              intro x
              by_cases hx : x ∈ fiberChoices F'
              · simp only [χA'_comp, χA'_uncomp, χB'_comp, χB'_uncomp, dite_eq_left hx]
                set A' := fiberMember hm F' x ((mem_fiberChoices (F:=F') (x:=x)).1 hx) with hA'_def
                set htx_mem : transportX i j F' x ∈ fiberChoices F :=
                  h_invol ▸ transportX_mem_fiberChoices_when_moving hij F' hswap' hx with htx_mem_def
                set B' := fiberMember hm F (transportX i j F' x)
                  ((mem_fiberChoices (F:=F) (x:=transportX i j F' x)).1 htx_mem) with hB'_def
                have hA'_iff : A' ∈ compressStep i j hij U ↔ (A' ∈ U ∧ B' ∈ U) := by
                  exact mem_compress_A_inr ⟨x, hx⟩
                have hB'_iff : B' ∈ compressStep i j hij U ↔ (A' ∈ U ∨ B' ∈ U) := by
                  exact mem_compress_B_inr ⟨x, hx⟩
                simp_rw [hA'_iff, hB'_iff]
                exact bool_indicator_and_or_eq (A' ∈ U) (B' ∈ U)
              · simp only [χA'_comp, χA'_uncomp, χB'_comp, χB'_uncomp, dite_eq_right hx]

            calc CF'_inr.card + CF_inr.card
              _ = (∑ x : Fin n, χA'_comp x) + (∑ x : Fin n, χB'_comp x) := by
                  rw [hCF'_sum, h_reindex_comp]
              _ = ∑ x : Fin n, (χA'_comp x + χB'_comp x) := by
                  rw [Finset.sum_add_distrib]
              _ = ∑ x : Fin n, (χA'_uncomp x + χB'_uncomp x) := by
                  congr 1
                  ext x
                  exact pointwise_id x
              _ = (∑ x : Fin n, χA'_uncomp x) + (∑ x : Fin n, χB'_uncomp x) := by
                  rw [Finset.sum_add_distrib]
              _ = UF'_inr.card + UF_inr.card := by
                  rw [← hUF'_sum, ← h_reindex_uncomp]

          show fiberCount hm (compressStep i j hij U) F' +
               fiberCount hm (compressStep i j hij U) (fiberBasePartner i j hij F') =
               fiberCount hm U F' + fiberCount hm U (fiberBasePartner i j hij F')
          simp only [h_invol]
          unfold fiberCount
          rw [← hCF'_def_inr, ← hCF_def_inr, ← hUF'_def_inr, ← hUF_def_inr]
          exact hgoal_inr
        _ = fiberCount hm U F' + fiberCount hm U F := by
          rw [h_invol]
        _ = fiberCount hm U F + fiberCount hm U F' := by
          ring

/-- Membership in `compressStep` for members of the partner fiber, when `j ∈ F` and `i ∉ F`.

With `F' = fiberBasePartner i j hij F`, the slice `F' ∪ {y}` belongs to `compressStep i j U` if
and only if either `F ∪ {x} ∈ U` for some `x ∉ F` with `y = transportX x` (it is the shift of
that set), or `F' ∪ {y} ∈ U` (it is fixed by the shift). This is a disjunction, in contrast to
the conjunction of `fiberMember_F_in_compressStep_simple`. -/
lemma fiberMember_F'_in_compressStep (hm : 0 < m) {i j : Fin n} (hij : i < j)
    (U : Finset (Slice n m)) (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1)
    (y : Fin n) (hy : y ∉ (fiberBasePartner i j hij F : Finset (Fin n))) :
    fiberMember hm (fiberBasePartner i j hij F) y hy ∈ compressStep i j hij U ↔
      (∃ (x : Fin n) (hx : x ∉ F.1), fiberMember hm F x hx ∈ U ∧
        y = transportX i j F x) ∨
      fiberMember hm (fiberBasePartner i j hij F) y hy ∈ U := by
  classical
  let S := fiberMember hm (fiberBasePartner i j hij F) y hy
  -- `S` is fixed by the shift
  have hS_fixed : Slice.shift i j hij S = S :=
    shift_fiberMember_F'_fixed hm hij F hF y hy

  rw [mem_compressStep_iff]
  constructor
  · -- Forward direction
    intro h
    rcases h with ⟨T, hT, hshift_eq⟩ | ⟨hS_in, _⟩
    · -- Image case: ∃ T ∈ U, shift T = S
      by_cases hy_j : y = j
      · -- case `y = j`: `j ∈ S`, so `T = S`
        right
        have hj_in_S : j ∈ (S : Finset (Fin n)) := by
          show j ∈ insert y (fiberBasePartner i j hij F).1
          rw [hy_j]
          unfold fiberBasePartner
          simp [hF]
        have hT_eq_S : T = S := shift_eq_self_of_target_has_j hij T S hj_in_S hshift_eq
        show S ∈ U
        rw [← hT_eq_S]
        exact hT
      · -- case `y ≠ j`: `j ∉ S`, so `shift_to_F'_fiber_preimage` applies
        have hi_in_S : i ∈ (S : Finset (Fin n)) := by
          show i ∈ insert y (fiberBasePartner i j hij F).1
          unfold fiberBasePartner
          simp [hF]
        have hj_not_in_S : j ∉ (S : Finset (Fin n)) := by
          show j ∉ insert y (fiberBasePartner i j hij F).1
          unfold fiberBasePartner
          simp [hF]
          constructor
          · exact Ne.symm hy_j
          · exact (ne_of_lt hij).symm

        have preimage := shift_to_F'_fiber_preimage hij T S hshift_eq
        rcases preimage with hT_eq_S | ⟨hj_in_T, hi_not_in_T, hexists⟩
        · -- case `T = S`
          right
          show S ∈ U
          rw [← hT_eq_S]
          exact hT
        · -- Otherwise `j ∈ T`, `i ∉ T` and `S = (T \ {j}) ∪ {i}`. Since also
          -- `S = {y} ∪ (F \ {j}) ∪ {i}` and `i ∉ T`, removing `i` and adding `j` back gives
          -- `T = F ∪ {y}`.

          have hy_not_F : y ∉ F.1 := by
            intro hy_in_F
            have : y ∈ (fiberBasePartner i j hij F).1 := by
              unfold fiberBasePartner
              simp [hF]
              cases Decidable.em (y = j) with
              | inl hy_eq_j => exact absurd hy_eq_j hy_j
              | inr hy_ne_j =>
                right
                simp_all [Finset.mem_erase]
            exact hy this

          left
          use y, hy_not_F
          constructor
          · have hT_eq : T = fiberMember hm F y hy_not_F := by
              apply Subtype.ext
              rcases hexists with ⟨hcard, hS_eq⟩
              have hS_val : (S : Finset (Fin n)) = insert i (T.1.erase j) := by
                exact congrArg Subtype.val hS_eq
              have hS_expand : (S : Finset (Fin n)) = insert y (insert i (F.1.erase j)) := by
                show insert y (fiberBasePartner i j hij F).1 = _
                unfold fiberBasePartner
                simp [hF]
              rw [hS_expand] at hS_val
              have : insert y (F.1.erase j) = T.1.erase j := by
                have h1 : insert y (insert i (F.1.erase j)) = insert i (insert y (F.1.erase j)) :=
                  Finset.insert_comm y i (F.1.erase j)
                rw [h1] at hS_val
                have hi_not_lhs : i ∉ insert y (F.1.erase j) := by
                  simp [Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · intro hi_eq_y
                    have : i ∈ (fiberBasePartner i j hij F).1 := by
                      unfold fiberBasePartner
                      simp [hF]
                    subst hi_eq_y
                    exact hy this
                  · intro _
                    exact hF.2
                have hi_not_rhs : i ∉ T.1.erase j := by
                  simp [Finset.mem_erase]
                  intro _
                  exact hi_not_in_T
                have : insert y (F.1.erase j) = T.1.erase j := by
                  ext x
                  constructor
                  · intro hx
                    by_cases hx_eq_i : x = i
                    · subst hx_eq_i
                      exact absurd hx hi_not_lhs
                    · simp [Finset.mem_insert, Finset.mem_erase] at hx ⊢
                      have : x ∈ insert i (insert y (F.1.erase j)) := by simp [Finset.mem_insert, hx]
                      rw [hS_val] at this
                      simp [Finset.mem_insert] at this
                      exact this.resolve_left hx_eq_i
                  · intro hx
                    by_cases hx_eq_i : x = i
                    · subst hx_eq_i
                      exact absurd hx hi_not_rhs
                    · simp [Finset.mem_insert, Finset.mem_erase] at hx ⊢
                      have : x ∈ insert i (T.1.erase j) := by simp [Finset.mem_insert, hx]
                      rw [← hS_val] at this
                      simp [Finset.mem_insert] at this
                      exact this.resolve_left hx_eq_i
                exact this
              have hj_not_in_lhs : j ∉ insert y (F.1.erase j) := by
                simp [Finset.mem_erase]
                exact Ne.symm hy_j
              calc T.1 = insert j (T.1.erase j) := by rw [Finset.insert_erase hj_in_T]
                     _ = insert j (insert y (F.1.erase j)) := by rw [this]
                     _ = insert y (insert j (F.1.erase j)) := Finset.insert_comm j y (F.1.erase j)
                     _ = insert y F.1 := by rw [Finset.insert_erase hF.1]
            rw [← hT_eq]
            exact hT
          · unfold transportX
            simp [hF]
            by_cases hy_i : y = i
            · -- `y = i` is impossible: `i ∈ fiberBasePartner F` but `y ∉ fiberBasePartner F`
              have : i ∈ (fiberBasePartner i j hij F).1 := by
                unfold fiberBasePartner
                simp [hF]
              subst hy_i
              exact absurd this hy
            · simp [hy_i]
    · -- Filter case: S ∈ U and shift S ∈ U
      right
      exact hS_in
  · -- Backward direction
    intro h
    rcases h with ⟨x, hx, hfib_in, hy_eq⟩ | hS_in
    · -- `S` is the shift of `F ∪ {x}`
      left
      use fiberMember hm F x hx, hfib_in
      have h := shift_fiberMember_F_to_F' hm hij F hF x hx
      subst hy_eq
      exact h
    · -- case `S ∈ U`
      right
      constructor
      · exact hS_in
      · rw [hS_fixed]
        exact hS_in

/-- Membership in `compressStep` for members of a fiber `F` with `j ∈ F`, `i ∉ F`.

The slice `A = F ∪ {x}` belongs to `compressStep i j U` if and only if both `A ∈ U` and its
partner `F' ∪ {transportX x} ∈ U`, where `F' = fiberBasePartner i j hij F`. A slice containing
`j` is not in the image of the shift unless it is fixed, so it can enter `compressStep U` only
when it and its shift both lie in `U`. -/
lemma fiberMember_F_in_compressStep_simple (hm : 0 < m) {i j : Fin n} (hij : i < j)
    (U : Finset (Slice n m)) (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1)
    (x : Fin n) (hx : x ∉ F.1) :
    fiberMember hm F x hx ∈ compressStep i j hij U ↔
      fiberMember hm F x hx ∈ U ∧
      fiberMember hm (fiberBasePartner i j hij F) (transportX i j F x)
        (by rw [← shift_eq_fiberBasePartner hij F hF]; exact transportX_not_mem_shiftF hij F hx) ∈ U := by
  let A := fiberMember hm F x hx
  let B := fiberMember hm (fiberBasePartner i j hij F) (transportX i j F x)
             (by rw [← shift_eq_fiberBasePartner hij F hF]; exact transportX_not_mem_shiftF hij F hx)

  have hshift_A : Slice.shift i j hij A = B :=
    shift_fiberMember_F_to_F' hm hij F hF x hx

  have hA_contains_j : j ∈ (A : Finset (Fin n)) := by
    show j ∈ insert x F.1
    simp [Finset.mem_insert]
    right
    exact hF.1

  rw [mem_compressStep_iff]
  constructor
  · -- Forward: A ∈ compressStep U → A ∈ U ∧ B ∈ U
    intro h
    rcases h with ⟨T, hT, hshift⟩ | ⟨hA_in, hshift_A_in⟩
    · -- Image case: ∃ T ∈ U with shift T = A
      -- `j ∈ A` and the shift never introduces `j`, so `T = A`
      have : T = A := shift_eq_self_of_target_has_j hij T A hA_contains_j hshift
      subst this
      constructor
      · exact hT
      · show B ∈ U
        have : B = A := by
          calc B = Slice.shift i j hij A := hshift_A.symm
               _ = A := hshift
        rw [this]
        exact hT
    · -- Filter case: A ∈ U ∧ shift A ∈ U
      constructor
      · exact hA_in
      · rw [hshift_A] at hshift_A_in
        exact hshift_A_in
  · -- Backward: A ∈ U ∧ B ∈ U → A ∈ compressStep U
    intro ⟨hA_in, hB_in⟩
    right
    constructor
    · exact hA_in
    · rw [hshift_A]
      exact hB_in

/-- If `j ∈ F` and `i ∉ F`, the count of `compressStep U` on the fiber over `F` is at most the
count of `U` on the fiber over the partner `F' = fiberBasePartner i j hij F`.

Each member `F ∪ {x}` of `compressStep U` has `F' ∪ {transportX x} ∈ U`
(`fiberMember_F_in_compressStep_simple`), and `transportX` is injective. -/
lemma fiberCount_compress_cross_bound (hm : 0 < m) (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) (F : Slice n (m - 1)) (hj_in : j ∈ F.1 ∧ i ∉ F.1) :
    fiberCount hm (compressStep i j hij U) F ≤ fiberCount hm U (fiberBasePartner i j hij F) := by
  classical
  unfold fiberCount
  let F' := fiberBasePartner i j hij F

  -- The image of the compressed fiber under transportX is contained in the target fiber
  have h_image_subset : ∀ s ∈ (fiberChoices F).attach.filter fun x =>
      fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U,
    ∃ t ∈ (fiberChoices F').attach.filter fun y =>
      fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U,
    t.val = transportX i j F s.val := by
    intro ⟨x, hx_mem⟩ hx_filter
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx_filter
    have hx_notin : x ∉ F.1 := (mem_fiberChoices (F:=F) (x:=x)).1 hx_mem
    rw [fiberMember_F_in_compressStep_simple hm hij U F hj_in x hx_notin] at hx_filter
    use ⟨transportX i j F x, transportX_mem_fiberChoices_when_moving hij F hj_in hx_mem⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, and_true]
    exact hx_filter.2

  -- transportX is injective, so the card of the domain ≤ card of the codomain
  have h_inj : ∀ s₁ ∈ (fiberChoices F).attach.filter fun x =>
      fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U,
    ∀ s₂ ∈ (fiberChoices F).attach.filter fun x =>
      fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U,
    transportX i j F s₁.val = transportX i j F s₂.val → s₁ = s₂ := by
    intro ⟨x₁, hx₁⟩ _ ⟨x₂, hx₂⟩ _ heq
    have := transportX_injective_on_fiberChoices F hj_in hx₁ hx₂ heq
    exact Subtype.ext this

  let S₁ := (fiberChoices F).attach.filter fun x =>
    fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U
  let S₂ := (fiberChoices F').attach.filter fun y =>
    fiberMember hm F' y.1 (fiberChoices_witness F' y) ∈ U

  have : S₁.card ≤ S₂.card := by
    classical
    let f : ↥S₁ → ↥S₂ := fun ⟨s, hs⟩ => by
      have hex := h_image_subset s hs
      exact ⟨hex.choose, hex.choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro ⟨⟨x₁, hx₁_fiber⟩, hx₁_in⟩ ⟨⟨x₂, hx₂_fiber⟩, hx₂_in⟩ hf_eq
      have h₁ := (h_image_subset ⟨x₁, hx₁_fiber⟩ hx₁_in).choose_spec.2
      have h₂ := (h_image_subset ⟨x₂, hx₂_fiber⟩ hx₂_in).choose_spec.2
      have : transportX i j F x₁ = transportX i j F x₂ := by
        calc transportX i j F x₁
            = (h_image_subset ⟨x₁, hx₁_fiber⟩ hx₁_in).choose.val := h₁.symm
          _ = (f ⟨⟨x₁, hx₁_fiber⟩, hx₁_in⟩).val.val := by simp [f]
          _ = (f ⟨⟨x₂, hx₂_fiber⟩, hx₂_in⟩).val.val := by rw [hf_eq]
          _ = (h_image_subset ⟨x₂, hx₂_fiber⟩ hx₂_in).choose.val := by simp [f]
          _ = transportX i j F x₂ := h₂
      have heq := h_inj ⟨x₁, hx₁_fiber⟩ hx₁_in ⟨x₂, hx₂_fiber⟩ hx₂_in this
      have : x₁ = x₂ := congrArg Subtype.val heq
      exact Subtype.ext (Subtype.ext this)
    rw [← Fintype.card_coe S₁, ← Fintype.card_coe S₂]
    exact Fintype.card_le_of_injective f hf_inj
  exact this

/-- If `j ∈ F` and `i ∉ F`, compression does not increase the fiber count over `F`.

By `fiberMember_F_in_compressStep_simple`, a member of this fiber lies in `compressStep U` only
if it lies in `U` (and its partner does too). -/
lemma fiberCount_compress_le_of_j_mem (hm : 0 < m) (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) (F : Slice n (m - 1)) (hj_in : j ∈ F.1 ∧ i ∉ F.1) :
    fiberCount hm (compressStep i j hij U) F ≤ fiberCount hm U F := by
  classical
  -- By `fiberMember_F_in_compressStep_simple`, the compressed fiber is a subset of the original.
  unfold fiberCount
  apply Finset.card_le_card
  intro ⟨x, hx_mem⟩ hfilter
  simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hfilter ⊢
  have hx_notin : x ∉ F.1 := fiberChoices_witness F ⟨x, hx_mem⟩
  rw [fiberMember_F_in_compressStep_simple hm hij U F hj_in x hx_notin] at hfilter
  exact hfilter.1

-- Arithmetic helpers for `fiberCount_pair_quadsum_le`.

/-- Conservation equality: if sums are equal and one pair matches, the other must too. -/
private lemma sum_eq_of_sum_eq_and_eq {a b a' b' : ℕ} (hsum : a' + b' = a + b)
    (heq : a = a') : b = b' := by omega

/-- Conservation equality: symmetric version. -/
private lemma sum_eq_of_sum_eq_and_eq' {a b a' b' : ℕ} (hsum : a' + b' = a + b)
    (heq : b = b') : a = a' := by omega

/-- Strict inequality from conservation: if a decreased, b must have increased. -/
private lemma sum_lt_of_sum_eq_and_lt {a b a' b' : ℕ} (hsum : a' + b' = a + b)
    (hlt : a' < a) : b < b' := by omega

/-- Strict inequality from conservation: symmetric version. -/
private lemma sum_lt_of_sum_eq_and_lt' {a b a' b' : ℕ} (hsum : a' + b' = a + b)
    (hlt : b' < b) : a < a' := by omega

/-- Delta equation from conservation: the amount a decreased equals the amount b increased. -/
private lemma delta_eq_of_sum_eq {a b a' b' : ℕ} (hsum : a' + b' = a + b)
    (ha'_le : a' ≤ a) (hb_le : b ≤ b') :
    (a : ℝ) - a' = b' - b := by
  have : a - a' = b' - b := by omega
  simp only [← Nat.cast_sub ha'_le, ← Nat.cast_sub hb_le, this]

/-- `2 * δ * x ≥ 0` when `δ > 0` and `x ≥ 0`. -/
private lemma two_mul_delta_mul_nonneg {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    2 * δ * x ≥ 0 := by nlinarith

/-- If `a'² + b'² - (a² + b²) = 2δx` and `2δx ≥ 0`, then `a'² + b'² ≥ a² + b²`. -/
private lemma sq_ge_of_sq_calc {a b a' b' δ x : ℝ}
    (hsq_calc : a' * a' + b' * b' - (a * a + b * b) = 2 * δ * x)
    (hnn : 2 * δ * x ≥ 0) :
    a' * a' + b' * b' ≥ a * a + b * b := by linarith

/-- If `i ∈ F` and `j ∉ F`, the partner `F' = fiberBasePartner i j hij F` has `j ∈ F'` and
`i ∉ F'`. -/
lemma fiberBasePartner_guard_swap {i j : Fin n} (hij : i < j) {F : Slice n (m - 1)}
    (hi_in : i ∈ F.1 ∧ j ∉ F.1) :
    j ∈ (fiberBasePartner i j hij F).1 ∧ i ∉ (fiberBasePartner i j hij F).1 := by
  unfold fiberBasePartner
  split_ifs with h1
  · -- case `j ∈ F`, `i ∉ F`: contradicts `i ∈ F`
    exact absurd h1.1 hi_in.2
  · -- case `i ∈ F`, `j ∉ F`: `F' = (F \ {i}) ∪ {j}`, so `j ∈ F'` and `i ∉ F'`
    constructor
    · simp [Finset.mem_insert]
    · simp [Finset.mem_insert, Finset.mem_erase, ne_of_lt hij]

/-- Compute a' from δ when a decreases: a' = a - δ as reals. -/
private lemma cast_sub_delta {a a' : ℕ} (ha'_lt : a' < a) :
    let δ := a - a'
    (a' : ℝ) = a - δ := by
  intro δ
  have hδ_le : δ ≤ a := Nat.sub_le a a'
  have hnat : (a' : ℕ) = a - δ := by omega
  rw [hnat]
  exact Nat.cast_sub hδ_le

/-- Compute b' from δ when b increases: b' = b + δ as reals. -/
private lemma cast_add_delta {a b a' b' : ℕ} (hsum : a' + b' = a + b) (ha'_lt : a' < a) :
    let δ := a - a'
    (b' : ℝ) = b + δ := by
  intro δ
  have hnat : (b' : ℕ) = b + (a - a') := by omega
  rw [hnat]
  push_cast
  rfl

/-- If `a' ≤ b` and `δ = a - a'`, then `δ + b - a ≥ 0`. -/
private lemma delta_sum_nonneg_of_cross_bound {a a' b : ℕ} (ha'_le : a' ≤ a)
    (hcross : a' ≤ b) : let δ := a - a'; (δ : ℝ) + b - a ≥ 0 := by
  intro δ
  have h1 : (a : ℝ) - δ = a' := by
    have hnat : (a - δ : ℕ) = a' := by omega
    calc (a : ℝ) - δ = (a - (a - a') : ℕ) := (Nat.cast_sub (Nat.sub_le a a')).symm
      _ = a' := by rw [hnat]
  have h2 : (a' : ℝ) ≤ b := Nat.cast_le.mpr hcross
  linarith

/-- For a moving pair `F ≠ F' = fiberBasePartner i j hij F`, the quadratic contribution of the
pair does not increase under compression. With `N = n - (m - 1)` (the size of each fiber),
`a, b` the counts of `U` over `F, F'` and `a', b'` those of `compressStep U`,
`a'(N-a') + b'(N-b') ≤ a(N-a) + b(N-b)`.

Compression preserves `a + b` (`fiberCount_pair_sum`), and the count that decreases ends up at
most the other original count (`fiberCount_compress_cross_bound`), so `a'² + b'² ≥ a² + b²`. -/
lemma fiberCount_pair_quadsum_le (hm : 0 < m) (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) (F : Slice n (m - 1))
    (hmove : fiberBasePartner i j hij F ≠ F) :
    let N := Fintype.card (Fin n) - (m - 1)
    let F' := fiberBasePartner i j hij F
    let a := fiberCount hm U F
    let b := fiberCount hm U F'
    let a' := fiberCount hm (compressStep i j hij U) F
    let b' := fiberCount hm (compressStep i j hij U) F'
    (a' : ℝ) * (N - a') + (b' : ℝ) * (N - b') ≤ (a : ℝ) * (N - a) + (b : ℝ) * (N - b) := by
  intro N F' a b a' b'
  -- `a' + b' = a + b`
  have hsum := fiberCount_pair_sum hm i j hij U F hmove

  -- By concavity of s(N-s), a sum-preserving redistribution toward a more unequal split
  -- decreases the quadratic sum.
  have hsum' : (a' : ℝ) + b' = a + b := by norm_cast
  -- Expand: a(N-a) + b(N-b) = aN - a² + bN - b² = N(a+b) - (a² + b²)
  -- Similarly: a'(N-a') + b'(N-b') = N(a'+b') - (a'² + b'²)
  -- Since `a + b = a' + b'`, it suffices to show `a² + b² ≤ a'² + b'²`.
  have expand1 : (a : ℝ) * (N - a) + b * (N - b) = N * (a + b) - (a * a + b * b) := by ring
  have expand2 : (a' : ℝ) * (N - a') + b' * (N - b') = N * (a' + b') - (a' * a' + b' * b') := by ring
  rw [expand1, expand2, hsum']
  suffices hsq : (a' : ℝ) * a' + b' * b' ≥ (a : ℝ) * a + b * b by linarith [hsq]

  have hguard := guard_of_fiberBasePartner_ne hij hmove


  cases hguard with
  | inl hj_in =>
    -- case `j ∈ F`, `i ∉ F`: compression can only move mass from `a` to `b`

    by_cases h_nochange : a = a'
    · -- No transfer case: a = a' implies b = b' by conservation
      have hb_eq : b = b' := sum_eq_of_sum_eq_and_eq hsum h_nochange
      simp [h_nochange, hb_eq]

    · -- Transfer case: a' < a, which means b' > b by conservation
      have ha'_lt : a' < a := Nat.lt_of_le_of_ne
        (fiberCount_compress_le_of_j_mem hm i j hij U F hj_in) (Ne.symm h_nochange)
      have hb_lt : b < b' := sum_lt_of_sum_eq_and_lt hsum ha'_lt
      have ha'_le : a' ≤ a := Nat.le_of_lt ha'_lt
      have hb_le : b ≤ b' := Nat.le_of_lt hb_lt
      set δ := a - a' with hδ_def
      have hδ_le : δ ≤ a := Nat.sub_le a a'

      -- Compute the sum-of-squares difference: (a-δ)² + (b+δ)² - (a² + b²) = 2δ(δ + b - a)
      have sq_calc : (a' : ℝ) * a' + b' * b' - (a * a + b * b) = 2 * δ * (δ + b - a) := by
        have ha' : (a' : ℝ) = a - δ := cast_sub_delta ha'_lt
        have hb' : (b' : ℝ) = b + δ := cast_add_delta hsum ha'_lt
        rw [ha', hb']; ring

      -- Cross-bound: a' ≤ b implies δ + b - a ≥ 0
      have key_ineq : a' ≤ b := fiberCount_compress_cross_bound hm i j hij U F hj_in
      have hδ_pos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ha'_lt)
      have hsum_nonneg : (δ : ℝ) + b - a ≥ 0 := delta_sum_nonneg_of_cross_bound ha'_le key_ineq
      have hprod_nonneg : 2 * (δ : ℝ) * (δ + b - a) ≥ 0 := two_mul_delta_mul_nonneg hδ_pos hsum_nonneg
      exact sq_ge_of_sq_calc sq_calc hprod_nonneg

  | inr hi_in =>
    -- case `i ∈ F`, `j ∉ F`: symmetrically, compression can only move mass from `b` to `a`
    have hj_in_F' := fiberBasePartner_guard_swap hij hi_in

    by_cases h_nochange : b = b'
    · -- No transfer case: b = b' implies a = a' by conservation
      have ha_eq : a = a' := sum_eq_of_sum_eq_and_eq' hsum h_nochange
      simp [ha_eq, h_nochange]

    · -- Transfer case: b' < b, which means a' > a by conservation
      have hb'_lt : b' < b := Nat.lt_of_le_of_ne
        (fiberCount_compress_le_of_j_mem hm i j hij U (fiberBasePartner i j hij F) hj_in_F')
        (Ne.symm h_nochange)
      have ha_lt : a < a' := sum_lt_of_sum_eq_and_lt' hsum hb'_lt
      have hb'_le : b' ≤ b := Nat.le_of_lt hb'_lt
      have ha_le : a ≤ a' := Nat.le_of_lt ha_lt
      set δ := b - b' with hδ_def
      have hδ_le : δ ≤ b := Nat.sub_le b b'

      -- Compute sum-of-squares difference: (a+δ)² + (b-δ)² - (a² + b²) = 2δ(δ + a - b)
      have sq_calc : (a' : ℝ) * a' + b' * b' - (a * a + b * b) = 2 * δ * (δ + a - b) := by
        have hsum_nat : a' + b' = a + b := hsum
        have ha_eq : a' = a + δ := by simp only [a, b, a', b', δ] at hsum_nat hb'_lt ⊢; omega
        have hb_eq : b' = b - δ := by simp only [b, b', δ] at hb'_lt ⊢; omega
        calc (a' : ℝ) * a' + b' * b' - (a * a + b * b)
            = ((a : ℝ) + δ) * (a + δ) + ((b : ℝ) - δ) * (b - δ) - (a * a + b * b) := by
                rw [ha_eq, hb_eq]; push_cast; rw [Nat.cast_sub hδ_le]
          _ = 2 * δ * (δ + a - b) := by ring

      -- Cross-bound via involution: b' ≤ a
      have key_ineq : b' ≤ a := by
        have cross_bound := fiberCount_compress_cross_bound hm i j hij U
          (fiberBasePartner i j hij F) hj_in_F'
        rw [fiberBasePartner_involutive i j hij F] at cross_bound
        exact cross_bound
      have hδ_pos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hb'_lt)
      have hsum_nonneg : (δ : ℝ) + a - b ≥ 0 := by
        have h1 : (b : ℝ) - δ = b' := by
          calc (b : ℝ) - δ = (b - (b - b') : ℕ) := (Nat.cast_sub hδ_le).symm
            _ = b' := by rw [Nat.sub_sub_self hb'_le]
        have h2 : (b' : ℝ) ≤ a := Nat.cast_le.mpr key_ineq
        linarith
      have hprod_nonneg : 2 * (δ : ℝ) * (δ + a - b) ≥ 0 := two_mul_delta_mul_nonneg hδ_pos hsum_nonneg
      exact sq_ge_of_sq_calc sq_calc hprod_nonneg

end Slice
