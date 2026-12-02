import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Slice.Profile.Identity
import Slice.BlockBump.BlockAverage
import Slice.Probability
import Slice.Card
import Slice.BlockBump.FiberIdentity
open Finset

/-!
# Block bump argument: monotonicity under left-compression

For a left-compressed family `U` of `r`-slices, the conditional means
`αᵢ = conditionalMean (indicator U) i` are nonincreasing in `i` (`alpha_monotone`), so the
average over the block `[0, m)` dominates the global mean (`block_avg_ge_mean`, via
`avg_prefix_ge_global_avg`). The file also proves auxiliary facts about fiber bases `F`
(`(r-1)`-slices) under a left shift: the fiber count does not decrease
(`fiberCount_antitone_shift`) and neither does `|F ∩ A_m|` (`intersection_block_antitone_shift`);
the expectation `E_F[|F ∩ A_m|] = ((r-1)/n) · m` (`expected_block_intersection`); and two
elementary inequalities (`product_lower_bound_on_subset`, `theta_ratio_lower_bound`).
Part of the block-bump argument (see `Slice.BlockBump`).
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-! ### Fiber bases under left shifts -/

/--
**Fiber counts do not decrease under left shifts.**

For left-compressed `U`, if `F' = Slice.shift i j hij F` with `j ∈ F` and `i ∉ F`,
then `T(F) ≤ T(F')`, where `T = fiberCount`.

**Proof idea**: the shift `F → F'` replaces coordinate `j` with `i < j`. Each accepted coordinate
`x` of the `F`-fiber (`F ∪ {x} ∈ U`) maps via `transportX` to an accepted coordinate of the
`F'`-fiber, because the corresponding member is the shift of `F ∪ {x}` and `U` is closed under
shifts. This map is injective, so `T(F) ≤ T(F')`.
-/
lemma _root_.Slice.UniqueTester.fiberCount_antitone_shift
    (hr : 0 < r)
    (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    {i j : Fin n} (hij : i < j)
    (F : Slice n (r - 1))
    (hF : j ∈ F.val ∧ i ∉ F.val) :
    fiberCount hr U F ≤
    fiberCount hr U (Slice.shift i j hij F) := by
  classical
  set F' := Slice.shift i j hij F
  let T  := fiberCount hr U
  have hTx_le_choices : T F ≤ (fiberChoices F).card :=
    fiberCount_le hr U F
  -- Inject the accepted choices of the `F`-fiber into those of the `F'`-fiber via `transportX`

  have charF := leftCompressed_threshold_characterization
      hr U hU_compressed

  have tr_comm := shift_member_comm hr hij
  let A_F :=
    (fiberChoices F).attach.filter (fun x =>
      fiberMember hr F x.1 (mem_fiberChoices.mp x.2) ∈ U)

  -- Pointwise: the transport of an accepted choice is accepted
  have pointwise :
    ∀ {x : Fin n} (hx : x ∉ F.val),
      fiberRank F x < T F →
      fiberMember hr F x hx ∈ U →
      fiberMember hr F'
        (transportX i j F x) (by
          -- The transported point is a valid choice for `F'`
          have hx_in_choices : x ∈ fiberChoices F := by
            apply mem_fiberChoices.mpr
            exact hx
          have htrans : transportX i j F x ∈ fiberChoices (fiberBasePartner i j hij F) :=
            transportX_mem_fiberChoices_when_moving hij F hF hx_in_choices
          have hF'_eq : F' = fiberBasePartner i j hij F := by
            conv_lhs => rw [show F' = Slice.shift i j hij F from rfl]
            exact shift_eq_fiberBasePartner hij F hF
          exact fiberChoices_mem_proof (F:=F') (x:=transportX i j F x) (hF'_eq.symm ▸ htrans)
        ) ∈ U := by
    intro x hxF hxRank hxMem
    have hcomm :=
      shift_member_comm hr (hij) (F:=F) (x:=x)
    have hF' : F' = Slice.shift i j hij F := rfl
    -- `fiberMember F' (transportX x) = shift (fiberMember F x)`, which lies in `U` by
    -- left-compression
    have : fiberMember hr F'
            (transportX i j F x)
            (transportX_not_mem_shiftF hij F hxF) ∈ U := by
      have heq : Slice.shift i j hij
                 (fiberMember hr F x hxF)
               =
               fiberMember hr F'
                 (transportX i j F x)
                 (transportX_not_mem_shiftF hij F hxF) := by
        simpa [hF'] using hcomm hxF
      have hclosed := hU_compressed hij
            (S := fiberMember hr F x hxF)
      simpa [heq] using hclosed hxMem
    exact this

  -- Compare cardinalities of the accepted-choice sets
  let B_F_attached : Finset {x // x ∈ fiberChoices F} :=
    (fiberChoices F).attach.filter (fun x =>
      let hx : x.1 ∉ F.val := fiberChoices_mem_proof (F:=F) x.1 x.2
      fiberMember hr F x.1 hx ∈ U)

  let B_F : Finset (Fin n) := B_F_attached.image (fun x => x.1)

  let B_F'_attached : Finset {y // y ∈ fiberChoices F'} :=
    (fiberChoices F').attach.filter (fun y =>
      let hy : y.1 ∉ F'.val := fiberChoices_mem_proof (F:=F') y.1 y.2
      fiberMember hr F' y.1 hy ∈ U)

  let B_F' : Finset (Fin n) := B_F'_attached.image (fun y => y.1)

  -- `|B_F| = T F` and `|B_F'| = T F'`
  have card_BF_eq_T : (B_F.card : ℝ) = fiberCount hr U F := by
    norm_cast
    unfold fiberCount
    have h_card_image : B_F.card = B_F_attached.card := by
      simp only [B_F]
      rw [Finset.card_image_of_injective]
      exact Subtype.val_injective
    rw [h_card_image]

  have card_BF'_eq_T' : (B_F'.card : ℝ) = fiberCount hr U F' := by
    norm_cast
    unfold fiberCount
    have h_card_image : B_F'.card = B_F'_attached.card := by
      simp only [B_F']
      rw [Finset.card_image_of_injective]
      exact Subtype.val_injective
    rw [h_card_image]

  -- `transportX` maps `B_F` into `B_F'`
  have map_into :
    ∀ {x}, x ∈ B_F →
      transportX i j F x ∈ B_F' := by
    intro x hxBF
    simp only [B_F] at hxBF
    obtain ⟨w, hw_in_attached, rfl⟩ := Finset.mem_image.mp hxBF

    have hxChoice : w.1 ∈ fiberChoices F := w.2

    have hxU : let hx : w.1 ∉ F.val := fiberChoices_mem_proof (F:=F) w.1 hxChoice
              fiberMember hr F w.1 hx ∈ U := by
      simp only [B_F_attached] at hw_in_attached
      have h := Finset.mem_filter.mp hw_in_attached
      exact h.2

    simp only [B_F']
    apply Finset.mem_image.mpr

    have htrans_mem : transportX i j F w.1 ∈ fiberChoices (fiberBasePartner i j hij F) :=
      transportX_mem_fiberChoices_when_moving hij F hF hxChoice
    have hF'_eq : F' = fiberBasePartner i j hij F := by
      have hshift : F' = Slice.shift i j hij F := rfl
      rw [hshift]
      exact shift_eq_fiberBasePartner hij F hF
    rw [← hF'_eq] at htrans_mem

    let y_sub : {y // y ∈ fiberChoices F'} := ⟨transportX i j F w.1, htrans_mem⟩

    use y_sub
    constructor
    · simp only [B_F'_attached]
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_attach _ _
      · have hx_notmem : w.1 ∉ F.val := fiberChoices_mem_proof (F:=F) w.1 hxChoice
        have hrank : fiberRank F w.1 < T F := by
          have h_char := charF F w.1 hx_notmem
          exact h_char.mp hxU
        exact pointwise hx_notmem hrank hxU
    · rfl

  -- `transportX` is injective on `B_F`
  have inj_on :
    Set.InjOn (transportX i j F) (↑B_F : Set (Fin n)) := by
    intro x hx y hy heq
    have hx_choices : x ∈ fiberChoices F := by
      have hx_in_B_F : x ∈ B_F := hx
      simp only [B_F] at hx_in_B_F
      obtain ⟨w, hw_in_attached, rfl⟩ := Finset.mem_image.mp hx_in_B_F
      exact w.2

    have hy_choices : y ∈ fiberChoices F := by
      have hy_in_B_F : y ∈ B_F := hy
      simp only [B_F] at hy_in_B_F
      obtain ⟨w, hw_in_attached, rfl⟩ := Finset.mem_image.mp hy_in_B_F
      exact w.2
    exact transportX_injective_on_fiberChoices F hF hx_choices hy_choices heq

  -- Therefore `|B_F| ≤ |B_F'|`
  have hcard_le : B_F.card ≤ B_F'.card := by
    apply Finset.card_le_card_of_injOn (f := transportX i j F)
    · intro x hx
      exact map_into hx
    · exact inj_on

  have hcard_le_real : (B_F.card : ℝ) ≤ (B_F'.card : ℝ) := by exact_mod_cast hcard_le
  simpa [card_BF_eq_T, card_BF'_eq_T'] using hcard_le_real

/--
**Block intersection does not decrease under left shifts.**

For the block `A_m = {0, ..., m-1}`, if `F'` is obtained from `F` by replacing
`j ∈ F` with `i < j` where `i ∉ F`, then `|F ∩ A_m| ≤ |F' ∩ A_m|`.

This holds because `A_m` is an initial segment: if `j ∈ A_m` (so `j < m`),
then `i < j < m` implies `i ∈ A_m`, so the shift swaps one element of `A_m` for another.
If `j ∉ A_m`, removing `j` does not change the intersection and adding `i` can only enlarge it.
-/
lemma _root_.Slice.UniqueTester.intersection_block_antitone_shift
    {i j : Fin n} (hij : i < j)
    (F : Slice n (r - 1))
    (hF : j ∈ F.val ∧ i ∉ F.val)
    (m : ℕ) (hm : m ≤ n) :
    (F.val ∩ block n m hm).card ≤
    ((Slice.shift i j hij F).val ∩ block n m hm).card := by
  classical

  let F' := Slice.shift i j hij F

  -- The shift operation on F: if j ∈ F and i ∉ F, replace j with i
  have h_shift_def : F'.val = insert i (F.val.erase j) := by
    show (Slice.shift i j hij F).val = insert i (F.val.erase j)
    rw [Slice.shift]
    split_ifs
    · rfl

  rw [h_shift_def]

  by_cases hj_in_block : j ∈ block n m hm
  · -- `j ∈ A_m`, so `i ∈ A_m` as well (`i < j < m`) and the shift swaps `j` for `i` inside `A_m`
    have hi_in_block : i ∈ block n m hm := by
      unfold block at hj_in_block ⊢
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj_in_block ⊢
      obtain ⟨k, hk_eq⟩ := hj_in_block
      -- j = castLE hm k, so j.val = k.val < m
      have hj_val : j.val < m := by
        have hk_lt := k.isLt
        rw [← hk_eq]
        simp only [Fin.castLE]
        exact hk_lt
      -- Since i < j, we have i.val < j.val < m
      have hi_val : i.val < m := by
        have : i.val < j.val := hij
        omega
      use ⟨i.val, hi_val⟩
      simp only [Fin.castLE]

    have h_card_preserved : (F.val ∩ block n m hm).card =
                             (insert i (F.val.erase j) ∩ block n m hm).card := by
      have hj_in_inter : j ∈ F.val ∩ block n m hm := by
        simp only [Finset.mem_inter]
        exact ⟨hF.1, hj_in_block⟩

      have hi_not_in_F : i ∉ F.val := hF.2

      have h1 : ((F.val ∩ block n m hm).erase j).card + 1 = (F.val ∩ block n m hm).card := by
        rw [Finset.card_erase_add_one hj_in_inter]

      have h2 : ((F.val ∩ block n m hm).erase j).card + 1 =
                (insert i (F.val.erase j) ∩ block n m hm).card := by
        have : insert i (F.val.erase j) ∩ block n m hm =
               insert i ((F.val.erase j) ∩ block n m hm) := by
          rw [Finset.insert_inter_of_mem hi_in_block]
        rw [this]
        rw [Finset.card_insert_of_notMem]
        · have : (F.val.erase j) ∩ block n m hm = (F.val ∩ block n m hm).erase j := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_erase, ne_eq]
            tauto
          rw [this]
        · intro h_mem
          simp only [Finset.mem_inter, Finset.mem_erase, ne_eq] at h_mem
          obtain ⟨⟨_, hx_F⟩, _⟩ := h_mem
          exact hi_not_in_F hx_F

      omega

    omega

  · -- `j ∉ A_m`, so removing `j` does not affect the intersection, and adding `i` can only
    -- enlarge it
    have h_erase_no_effect : (F.val.erase j) ∩ block n m hm = F.val ∩ block n m hm := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase, ne_eq]
      constructor
      · intro ⟨⟨_, hx_F⟩, hx_block⟩
        exact ⟨hx_F, hx_block⟩
      · intro ⟨hx_F, hx_block⟩
        refine ⟨⟨?_, hx_F⟩, hx_block⟩
        intro heq
        subst heq
        exact hj_in_block hx_block

    calc (F.val ∩ block n m hm).card
        = ((F.val.erase j) ∩ block n m hm).card := by rw [h_erase_no_effect]
      _ ≤ (insert i (F.val.erase j) ∩ block n m hm).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_inter] at hx ⊢
          exact ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩

/--
**Expected block intersection on a random fiber base.**

For `1 < r < n`, `A_m = {0, ..., m-1}` and a uniformly random `(r-1)`-subset `F ⊆ [n]`,
`E[|F ∩ A_m|] = ((r-1)/n) · m`.

This is the hypergeometric expectation: for each `u ∈ [n]`,
`Pr[u ∈ F] = C(n-1, r-2)/C(n, r-1) = (r-1)/n`, so by linearity
`E[|F ∩ A_m|] = ∑_{u ∈ A_m} Pr[u ∈ F] = m · (r-1)/n`.
-/
lemma _root_.Slice.UniqueTester.expected_block_intersection
    (m : ℕ) (hm : m ≤ n)
    (hr : 1 < r) (hrn : r < n) :
    avg (fun F : Slice n (r - 1) => (Finset.card (F.val ∩ block n m hm) : ℝ)) =
    ((r - 1 : ℝ) / (n : ℝ)) * m := by
  classical
  -- The number of `(r-1)`-slices is `C(n, r-1) > 0`
  have hNpos : 0 < Fintype.card (Slice n (r - 1)) := by
    rw [Slice.card]
    have hr' : r - 1 < n := by
      cases r with
      | zero => contradiction
      | succ r' =>
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        exact Nat.lt_of_succ_lt hrn
    exact Nat.choose_pos (Nat.le_of_lt hr')
  unfold avg
  have : (fun F : Slice n (r - 1) => (Finset.card (F.val ∩ block n m hm) : ℝ))
        = (fun F => ((block n m hm).sum (fun u => (if u ∈ F.val then (1:ℝ) else 0)))) := by
    funext F
    have h_inter : F.val ∩ block n m hm = Finset.filter (fun u => u ∈ F.val) (block n m hm) := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter]
      tauto
    simp only [h_inter, Finset.sum_boole]
  rw [this]
  -- Swap sums (finite Fubini)
  have hswap :
    (∑ F : Slice n (r - 1),
       ∑ u ∈ block n m hm, (if u ∈ F.val then (1 : ℝ) else 0))
    =
    (∑ u ∈ block n m hm,
       ∑ F : Slice n (r - 1), (if u ∈ F.val then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm]
  rw [hswap]
  have count_containing :
    ∀ u : Fin n,
      ((Finset.filter (fun F : Slice n (r - 1) => u ∈ F.val) Finset.univ).card : ℝ)
      = (Nat.choose (n - 1) (r - 2) : ℝ) := by
    intro u
    have hr' : 0 < r - 1 := by omega
    simpa [Nat.sub_sub] using (card_slices_containing (n := n) (m := r - 1) hr' u)

  have total_fibers : (Fintype.card (Slice n (r - 1)) : ℝ) = Nat.choose n (r - 1) := by
    rw [Slice.card]

  calc
    (∑ u ∈ block n m hm,
       ∑ F : Slice n (r - 1), (if u ∈ F.val then (1 : ℝ) else 0))
      / (Fintype.card (Slice n (r - 1)) : ℝ)
    = (∑ u ∈ block n m hm,
         ((Finset.filter (fun F : Slice n (r - 1) => u ∈ F.val) Finset.univ).card : ℝ))
      / (Fintype.card (Slice n (r - 1)) : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_boole]
  _ = (∑ _u ∈ block n m hm, (Nat.choose (n - 1) (r - 2) : ℝ))
      / (Nat.choose n (r - 1) : ℝ) := by
        rw [total_fibers]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        exact count_containing u
  _ = (block n m hm).card * (Nat.choose (n - 1) (r - 2) : ℝ)
      / (Nat.choose n (r - 1) : ℝ) := by
        simp
  _ = (m : ℝ) * ((Nat.choose (n - 1) (r - 2) : ℝ) / (Nat.choose n (r - 1) : ℝ)) := by
        have h_card_block : (block n m hm).card = m := by
          simp [block, Finset.card_image_of_injective _ (Fin.castLE_injective hm)]
        rw [h_card_block]
        ring
  _ = (m : ℝ) * ((r - 1 : ℝ) / (n : ℝ)) := by
        congr 1
        -- `C(n-1, r-2)/C(n, r-1) = (r-1)/n`, from `n · C(n-1, r-2) = C(n, r-1) · (r-1)`
        -- (`Probability.choose_mul_eq_of_pos`)
        have hn_pos' : 0 < n := by omega
        have hr1_pos : 0 < r - 1 := by omega
        have h_succ := Probability.choose_mul_eq_of_pos hn_pos' hr1_pos
        have hn_pos : 0 < n := by omega
        have hC_pos : 0 < Nat.choose n (r - 1) := by
          apply Nat.choose_pos; omega
        have h_cast : (n : ℝ) * (Nat.choose (n - 1) (r - 2) : ℝ) =
                     (Nat.choose n (r - 1) : ℝ) * (r - 1 : ℝ) := by
          have h_temp := congrArg (Nat.cast : ℕ → ℝ) h_succ
          simp only [Nat.cast_mul] at h_temp
          simpa [Nat.sub_sub, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] using h_temp
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
        have hC_ne : (Nat.choose n (r - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hC_pos)
        have : (Nat.choose (n - 1) (r - 2) : ℝ) / (Nat.choose n (r - 1) : ℝ) = (r - 1 : ℝ) / (n : ℝ) := by
          have h_ratio : (Nat.choose (n - 1) (r - 2) : ℝ) * (n : ℝ) =
                        (Nat.choose n (r - 1) : ℝ) * (r - 1 : ℝ) := by
            linarith [h_cast]
          field_simp [hn_ne, hC_ne]
          exact h_ratio
        exact this
  _ = ((r - 1 : ℝ) / (n : ℝ)) * m := by ring

/--
**Product lower bound on a subset.**

If `X ≥ 0` and `Y ≥ 0` everywhere and `Y ≥ t` on a subset `D`, then
`t · E[X · 1_D] ≤ E[X · Y]`, with `E` the uniform average over `α`.
-/
lemma _root_.Slice.UniqueTester.product_lower_bound_on_subset
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (X Y : α → ℝ)
    (D : Finset α)
    (t : ℝ)
    (hX_nonneg : ∀ x, 0 ≤ X x)
    (hY_nonneg : ∀ x, 0 ≤ Y x)
    (hY_lower : ∀ x ∈ D, t ≤ Y x) :
    t * avg (fun x => if x ∈ D then X x else 0) ≤
    avg (fun x => X x * Y x) := by
  unfold avg
  have h_card_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_comm t]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc (∑ x, if x ∈ D then X x else 0) * t
      = ∑ x, ((if x ∈ D then X x else 0) * t) := by simp only [Finset.sum_mul]
    _ = ∑ x, (if x ∈ D then t * X x else 0) := by
        congr 1; ext x; split_ifs <;> ring
    _ ≤ ∑ x, (if x ∈ D then (Y x) * X x else 0) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs with hx
        · apply mul_le_mul_of_nonneg_right (hY_lower x hx) (hX_nonneg x)
        · exact le_refl 0
    _ ≤ ∑ x, X x * Y x := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · ring_nf; exact le_refl _
        · exact mul_nonneg (hX_nonneg x) (hY_nonneg x)

/--
**Ratio bound for `θ'/θ`.**

For `θ = r/n` and `θ' = (r-1)/(n-1)`, we have `θ'/θ ≥ 1/2` when `n ≥ 3` and `r ≥ 2`.
-/
lemma _root_.Slice.UniqueTester.theta_ratio_lower_bound
    (hr : 2 ≤ r) (hn : 3 ≤ n)
    (θ : ℝ) (hθ : θ = r / n)
    (θ' : ℝ) (hθ' : θ' = (r - 1 : ℝ) / (n - 1)) :
    1 / 2 ≤ θ' / θ := by
  rw [hθ, hθ']
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have : 3 ≤ n := hn
    have : 2 ≤ (n : ℝ) := by norm_cast; omega
    linarith
  have hr1_pos : (0 : ℝ) < r - 1 := by
    have : 2 ≤ r := hr
    have : 2 ≤ (r : ℝ) := by exact Nat.cast_le.mpr this
    linarith

  field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos, ne_of_gt hn1_pos]
  -- After clearing denominators: `r(n-1) ≤ 2(r-1)n`, i.e. `2n ≤ rn + r`
  have hr_ge : (r : ℝ) ≥ 2 := by exact Nat.cast_le.mpr hr
  have hn_ge : (n : ℝ) ≥ 3 := by exact Nat.cast_le.mpr hn
  nlinarith [sq_nonneg ((r : ℝ) - 1), sq_nonneg ((n : ℝ) - 1)]

/--
**Conditional means are monotone for left-compressed families.**

For `0 < r ≤ n`, a left-compressed `U` and `i < j`, we have `αᵢ ≥ αⱼ`. The two conditional
means have the same denominator, and the `(i,j)`-shift is an injection from
`{S ∈ U : j ∈ S, i ∉ S}` into `{S ∈ U : i ∈ S, j ∉ S}`, so `|{S ∈ U : i ∈ S}| ≥ |{S ∈ U : j ∈ S}|`.
-/
lemma _root_.Slice.UniqueTester.alpha_monotone
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (hU : Slice.LeftCompressed U)
    {i j : Fin n} (hij : i < j) :
    conditionalMean (indicator U) i ≥ conditionalMean (indicator U) j := by
  classical
  rw [conditionalMean_indicator hr hrn U i, conditionalMean_indicator hr hrn U j]

  have h_denom_eq : (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) Finset.univ) : ℝ) =
                     (Finset.card (Finset.filter (fun S : Slice n r => j ∈ S.val) Finset.univ) : ℝ) := by
    have hi := card_slices_containing hr i
    have hj := card_slices_containing hr j
    simp only [hi, hj]

  -- Numerator inequality `|{S ∈ U : i ∈ S}| ≥ |{S ∈ U : j ∈ S}|`, via the shift from `j` to `i`
  have h_num_ineq : (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) ≥
                     (Finset.card (Finset.filter (fun S => j ∈ S.val) U) : ℝ) := by
    let B := Finset.filter (fun S => j ∈ S.val ∧ i ∉ S.val) U

    have h_shift_in_U : ∀ S ∈ B, Slice.shift i j hij S ∈ U := by
      intro S hS
      have hS_in_U : S ∈ U := Finset.mem_filter.mp hS |>.1
      exact hU hij hS_in_U

    have h_shift_props : ∀ S ∈ B, i ∈ (Slice.shift i j hij S).val ∧
                                   j ∉ (Slice.shift i j hij S).val := by
      intro S hS
      have ⟨hj_in, hi_notin⟩ := (Finset.mem_filter.mp hS).2
      constructor
      · have : (Slice.shift i j hij S).val = insert i (S.val.erase j) := by
          simpa using congrArg Subtype.val
            (Slice.shift_applicable (hij := hij) (S := S) hj_in hi_notin)
        rw [this]
        exact Finset.mem_insert_self i _
      · have : (Slice.shift i j hij S).val = insert i (S.val.erase j) := by
          simpa using congrArg Subtype.val
            (Slice.shift_applicable (hij := hij) (S := S) hj_in hi_notin)
        rw [this]
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        constructor
        · exact (ne_of_lt hij).symm
        · intro ⟨_, hj_mem⟩
          contradiction

    have h_inj : ∀ S₁ ∈ B, ∀ S₂ ∈ B,
        Slice.shift i j hij S₁ = Slice.shift i j hij S₂ → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h₁ := (Finset.mem_filter.mp hS₁).2
      have h₂ := (Finset.mem_filter.mp hS₂).2
      exact Slice.shift_injective_applicable h₁ h₂ heq

    let A := Finset.filter (fun S => i ∈ S.val ∧ j ∉ S.val) U
    let C := Finset.filter (fun S => i ∈ S.val ∧ j ∈ S.val) U

    -- The shift maps `B` into `A`
    have h_shift_in_A : ∀ S ∈ B, Slice.shift i j hij S ∈ A := by
      intro S hS
      rw [Finset.mem_filter]
      constructor
      · exact h_shift_in_U S hS
      · exact h_shift_props S hS

    have h_card_B_le_A : Finset.card B ≤ Finset.card A := by
      apply Finset.card_le_card_of_injOn (Slice.shift i j hij)
      · exact h_shift_in_A
      · intro S₁ hS₁ S₂ hS₂ heq
        exact h_inj S₁ hS₁ S₂ hS₂ heq

    have h_split_i : Finset.filter (fun S => i ∈ S.val) U = A ∪ C := by
      ext S
      simp [A, C, Finset.mem_filter, Finset.mem_union]
      tauto

    have h_split_j : Finset.filter (fun S => j ∈ S.val) U = B ∪ C := by
      ext S
      simp [B, C, Finset.mem_filter, Finset.mem_union]
      tauto

    -- `|B ∪ C| ≤ |A ∪ C|`
    have h_disj_BC : Disjoint B C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      ext S
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hS_B hS_C
      have ⟨_, ⟨_, hi_notin⟩⟩ := Finset.mem_filter.mp hS_B
      have ⟨_, ⟨hi_in, _⟩⟩ := Finset.mem_filter.mp hS_C
      exact hi_notin hi_in

    have h_disj_AC : Disjoint A C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      ext S
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hS_A hS_C
      have ⟨_, ⟨_, hj_notin⟩⟩ := Finset.mem_filter.mp hS_A
      have ⟨_, ⟨_, hj_in⟩⟩ := Finset.mem_filter.mp hS_C
      exact hj_notin hj_in

    calc (Finset.card (Finset.filter (fun S => j ∈ S.val) U) : ℝ)
        = Finset.card (B ∪ C) := by rw [h_split_j]
      _ = (Finset.card B + Finset.card C : ℝ) := by
          norm_cast
          rw [Finset.card_union_of_disjoint h_disj_BC]
      _ ≤ (Finset.card A + Finset.card C : ℝ) := by
          norm_cast
          exact Nat.add_le_add_right h_card_B_le_A _
      _ = Finset.card (A ∪ C) := by
          norm_cast
          rw [← Finset.card_union_of_disjoint h_disj_AC]
      _ = Finset.card (Finset.filter (fun S => i ∈ S.val) U) := by rw [← h_split_i]

  -- Equal positive denominators and the numerator inequality give the inequality of ratios
  have h_denom_pos : (0 : ℝ) < (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) Finset.univ) : ℝ) := by
    have h_choose : 0 < Nat.choose (n - 1) (r - 1) := by
      apply Nat.choose_pos
      omega
    have h_card_eq := card_slices_containing hr i
    rw [h_card_eq]
    exact Nat.cast_pos.mpr h_choose

  rw [h_denom_eq] at h_denom_pos ⊢
  exact div_le_div_of_nonneg_right h_num_ineq (le_of_lt h_denom_pos)

/--
**Prefix average dominates global average for antitone sequences.**

For `0 < m ≤ n` and a nonincreasing sequence `a₀ ≥ a₁ ≥ ... ≥ a_{n-1}`, the average of the
first `m` elements is at least the global average: `(1/m)∑_{i<m} aᵢ ≥ (1/n)∑_{i<n} aᵢ`.

This is the inequality behind `block_avg_ge_mean`.
-/
lemma _root_.Slice.UniqueTester.avg_prefix_ge_global_avg
    {n m : ℕ} (hm : 0 < m ∧ m ≤ n)
    (a : Fin n → ℝ)
    (mono : ∀ {i j : Fin n}, i ≤ j → a i ≥ a j) :
    ( (∑ i : Fin m, a (Fin.castLE hm.2 i)) / (m : ℝ) ) ≥
    ( (∑ i : Fin n, a i) / (n : ℝ) ) := by
  have hm_pos := hm.1
  have hm_le := hm.2

  -- Case `n = m`
  by_cases hnm : n = m
  · subst hnm
    simp

  -- Case `m < n`
  have hn_gt_m : m < n := Nat.lt_of_le_of_ne hm_le (Ne.symm hnm)
  have hn_pos : 0 < n := Nat.lt_trans hm_pos hn_gt_m

  have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos

  -- Clearing denominators: `n · ∑_{i<m} aᵢ ≥ m · ∑_{i<n} aᵢ`
  suffices h_suff : (n : ℝ) * (∑ i : Fin m, a (Fin.castLE hm_le i)) ≥
                     (m : ℝ) * (∑ i : Fin n, a i) by
    have : (∑ i : Fin n, a i) / (n : ℝ) ≤ (∑ i : Fin m, a (Fin.castLE hm_le i)) / (m : ℝ) := by
      rw [div_le_div_iff₀ hn_pos_real hm_pos_real]
      calc (∑ i : Fin n, a i) * (m : ℝ)
          = (m : ℝ) * (∑ i : Fin n, a i) := mul_comm _ _
        _ ≤ (n : ℝ) * (∑ i : Fin m, a (Fin.castLE hm_le i)) := h_suff
        _ = (∑ i : Fin m, a (Fin.castLE hm_le i)) * (n : ℝ) := mul_comm _ _
    exact this

  let S_m := ∑ i : Fin m, a (Fin.castLE hm_le i)

  -- Write `∑_{i<n} aᵢ = S_m + ∑_{m ≤ i < n} aᵢ`, where the tail is at most `(n-m) · a_{m-1}` and
  -- `S_m ≥ m · a_{m-1}`

  -- The smallest element of the prefix
  let a_min := a (Fin.castLE hm_le ⟨m - 1, by omega⟩)

  -- Tail elements are `≤ a_min`
  have h_tail_le : ∀ i : Fin n, m ≤ i.val → a i ≤ a_min := by
    intro i hi
    apply mono
    simp [Fin.le_iff_val_le_val, Fin.castLE]
    omega

  -- Prefix elements are `≥ a_min`
  have h_prefix_ge : ∀ j : Fin m, a_min ≤ a (Fin.castLE hm_le j) := by
    intro j
    apply mono
    simp [Fin.le_iff_val_le_val, Fin.castLE]
    omega

  have h_Sm_ge : S_m ≥ (m : ℝ) * a_min := by
    calc S_m
        = ∑ j : Fin m, a (Fin.castLE hm_le j) := rfl
      _ ≥ ∑ j : Fin m, a_min := by
          apply Finset.sum_le_sum
          intro j _
          exact h_prefix_ge j
      _ = (m : ℝ) * a_min := by
          rw [Finset.sum_const]
          simp [Fintype.card_fin]

  have h_tail_bound : (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), a i) ≤ ((n - m) : ℝ) * a_min := by
    -- The tail has `n - m` elements, in bijection with `Ico m n`
    have h_card : (Finset.univ.filter (fun i : Fin n => m ≤ i.val)).card = n - m := by
      trans (Finset.Ico m n).card
      · apply Finset.card_bij (fun (i : Fin n) _ => i.val)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
          exact ⟨hi.2, i.isLt⟩
        · intro i j hi hj heq
          exact Fin.ext heq
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          use ⟨k, hk.2⟩
          refine ⟨?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hk.1
          · rfl
      · exact Nat.card_Ico m n
    calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), a i)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), a_min := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [Finset.mem_filter] at hi
          exact h_tail_le i hi.2
      _ = (Finset.univ.filter (fun i : Fin n => m ≤ i.val)).card * a_min := by
          rw [Finset.sum_const]
          simp only [nsmul_eq_mul]
      _ = ((n - m) : ℝ) * a_min := by
          rw [h_card]
          simp only [Nat.cast_sub hm_le]

  -- Split the full sum into prefix and tail
  have h_split : (∑ i : Fin n, a i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), a i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), a i) := by
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < m)]
    congr 2
    ext i
    simp

  -- The prefix part is `S_m`
  have h_first_part : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), a i) = S_m := by
    have h_eq : (Finset.univ.filter (fun i : Fin n => i.val < m)) =
                (Finset.univ : Finset (Fin m)).image (fun j => Fin.castLE hm_le j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        use Fin.mk i.val hi
        apply Fin.ext
        simp only [Fin.val_castLE]
      · intro hi
        obtain ⟨j, _, rfl⟩ := hi
        simp only [Fin.val_castLE]
        exact j.isLt
    rw [h_eq]
    rw [Finset.sum_image]
    intro j₁ _ j₂ _ heq
    exact Fin.castLE_injective hm_le heq

  rw [h_first_part] at h_split

  calc (n : ℝ) * S_m
      = ((m : ℝ) + ((n - m) : ℝ)) * S_m := by
          have : m + (n - m) = n := by omega
          norm_cast
          rw [this]
    _ = (m : ℝ) * S_m + ((n - m) : ℝ) * S_m := by ring
    _ ≥ (m : ℝ) * S_m + ((n - m) : ℝ) * ((m : ℝ) * a_min) := by
        simp
        apply mul_le_mul_of_nonneg_left h_Sm_ge
        norm_cast
        omega
    _ = (m : ℝ) * S_m + (m : ℝ) * (((n - m) : ℝ) * a_min) := by ring
    _ ≥ (m : ℝ) * S_m + (m : ℝ) * (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), a i) := by
        simp
        apply mul_le_mul_of_nonneg_left h_tail_bound (le_of_lt hm_pos_real)
    _ = (m : ℝ) * (S_m + (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), a i)) := by ring
    _ = (m : ℝ) * (∑ i : Fin n, a i) := by rw [← h_split]

/--
**Block average dominates the global mean for left-compressed families.**

For `0 < r < n`, a left-compressed `U` and `0 < m ≤ n`,
`mean(1_U) ≤ blockAvgConditional(1_U, m)`.

This follows from `alpha_monotone` (conditional means are nonincreasing),
`sum_conditionalMean` (they average to `mean(1_U)`) and `avg_prefix_ge_global_avg`.
-/
lemma _root_.Slice.UniqueTester.block_avg_ge_mean
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n)
    (μ : ℝ) (hμ : μ = mean (indicator U)) :
    μ ≤ blockAvgConditional (indicator U) m hm := by
  -- `aᵢ := conditionalMean (indicator U) i`
  let a : Fin n → ℝ := fun i => conditionalMean (indicator U) i

  -- `a` is nonincreasing (`alpha_monotone`)
  have mono : ∀ {i j : Fin n}, i ≤ j → a i ≥ a j := by
    intro i j hijle
    rcases lt_or_eq_of_le hijle with hij | hij
    · exact alpha_monotone hr (Nat.le_of_lt hrn) U hU_compressed hij
    · subst hij
      exact le_refl _

  -- The average of `a` is `μ` (`sum_conditionalMean`)
  have avg_all : (∑ i : Fin n, a i) / (n : ℝ) = μ := by
    have h_sum := sum_conditionalMean hr hrn (indicator U)
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact Nat.cast_pos.mpr this
    field_simp [hn_pos.ne']
    rw [mul_comm]
    convert h_sum using 1
    unfold mean at hμ
    rw [hμ]
    unfold avg
    ring

  have prefix_ge : (∑ i : Fin m, a (Fin.castLE hm i)) / (m : ℝ) ≥ (∑ i : Fin n, a i) / (n : ℝ) := by
    exact avg_prefix_ge_global_avg ⟨hm_pos, hm⟩ a mono

  -- Conclude from the definition of `blockAvgConditional`
  calc μ
      = (∑ i : Fin n, a i) / (n : ℝ) := by rw [← avg_all]
    _ ≤ (∑ i : Fin m, a (Fin.castLE hm i)) / (m : ℝ) := prefix_ge
    _ = avg (fun i : Fin m => a (Fin.castLE hm i)) := by
        unfold avg
        simp [Fintype.card_fin]
    _ = blockAvgConditional (indicator U) m hm := by
        unfold blockAvgConditional
        rfl


end -- noncomputable section

end
end Slice
