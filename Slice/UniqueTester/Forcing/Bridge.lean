/-
Slice/UniqueTester/Forcing/Bridge.lean
-/
import Slice.BlockBump.BlockAverage
import Slice.UniqueTester.Forcing.BlockFunctional
import Slice.BlockBump
import Slice.UniqueTester.Forcing.BumpUpper
import Slice.BlockBump.AvgMinTail
import Slice.PermAction  -- only for notations; can be dropped if unused
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean
import Probability.Average.Basic
import Slice.Colex.Basic
import Mathlib.Order.Monotone.Monovary
import Mathlib.Algebra.Order.Chebyshev
import Slice.Fiber.MemberChoice
open Finset
open scoped BigOperators

namespace Slice.UniqueTester
open Probability

/-! ## Co-monotonicity of Block Intersection and Fiber Threshold

For left-compressed families U, the functions X(F) = |F ∩ A_m| (block intersection)
and Y(F) = T(F) (fiber threshold) satisfy E[XY] ≥ E[X]·E[Y].

This positive correlation arises because both X and Y favor fibers with small elements:
- X is larger when F has more elements in {0,...,m-1}
- Y is larger when F is "more compressed" (for left-compressed U)

The proof uses the Monovary/Chebyshev framework from Mathlib.
-/

/-! ### Sanity check: brute force testing of Monovary for small cases -/

/-- Boolean test for left-compressed property -/
def isLeftCompressedBool (n r : ℕ) (U : Finset (Slice n r)) : Bool :=
  decide (∀ i j : Fin n, ∀ hij : i < j, ∀ S : Slice n r, S ∈ U → Slice.shift i j hij S ∈ U)

/-- Boolean test for Monovary property on block intersection vs fiber threshold -/
noncomputable def monovaryBlockInterFiberThresholdBool
    (n r m : ℕ) (hr : 0 < r) (_hrn : r < n) (hm : m ≤ n)
    (U : Finset (Slice n r)) : Bool :=
  let A_m := block n m hm
  let X (F : Slice n (r-1)) : ℕ := (F.1 ∩ A_m).card
  let Y (F : Slice n (r-1)) : ℕ := fiberCount hr U F
  decide (∀ F G : Slice n (r-1), Y F < Y G → X F ≤ X G)

-- Note: Since fiberCount uses classical logic, we can't use #eval directly.
-- Testing can be done via native_decide in proofs or by creating computable
-- approximations for specific small cases.

/-! ## Coordinate Degree Framework

For left-compressed families, the covariance bound E[XY] ≥ E[X]E[Y] is proved using
coordinate degrees. The degree of coordinate i is the number of slices in U containing i.
-/

/-- Number of slices in U containing coordinate i -/
def coordinateDegree {n r : ℕ} (U : Finset (Slice n r)) (i : Fin n) : ℕ :=
  (U.filter (fun S : Slice n r => i ∈ S.val)).card

/-- The sum of all coordinate degrees equals r times |U|.
Each slice S ∈ U contributes 1 to exactly r coordinates. -/
lemma sum_coordinateDegree_eq {n r : ℕ}
    (U : Finset (Slice n r)) :
    ∑ i : Fin n, coordinateDegree U i = r * U.card := by
  -- Double counting: count pairs (i, S) with i ∈ S, S ∈ U
  -- LHS: for each i, count S ∈ U with i ∈ S
  -- RHS: for each S ∈ U, count i with i ∈ S (which is r)
  simp only [coordinateDegree]
  -- Swap sum order: ∑_i |{S ∈ U : i ∈ S}| = ∑_{S ∈ U} |{i : i ∈ S}|
  calc ∑ i : Fin n, (U.filter (fun S => i ∈ S.val)).card
      = ∑ i : Fin n, ∑ S ∈ U, if i ∈ S.val then 1 else 0 := by
        congr 1; ext i
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ S ∈ U, ∑ i : Fin n, if i ∈ S.val then 1 else 0 := Finset.sum_comm
    _ = ∑ S ∈ U, S.val.card := by
        congr 1; ext S
        -- sum_boole: ∑ x ∈ s, if p x then 1 else 0 = #{x ∈ s | p x}
        rw [Finset.sum_boole]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    _ = ∑ _S ∈ U, r := by
        congr 1; ext S
        exact Slice.card_coe S
    _ = r * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For left-compressed U, coordinate degrees are antitone: i < j implies deg(j) ≤ deg(i).
This follows by building an injection from slices containing j (but not i) to slices
containing i (but not j) via the shift operation. -/
lemma deg_antitone_leftCompressed {n r : ℕ} (_hr : 0 < r)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
    {i j : Fin n} (hij : i < j) :
    coordinateDegree U j ≤ coordinateDegree U i := by
  -- Split U_j and U_i by whether they contain the other coordinate
  -- U_j = A_ij ∪ Both, where A_ij = {S : j ∈ S, i ∉ S}
  -- U_i = B_ij ∪ Both, where B_ij = {S : i ∈ S, j ∉ S}
  -- Show |A_ij| ≤ |B_ij| via injection f(S) = shift i j S
  let U_j := U.filter (fun S : Slice n r => j ∈ S.val)
  let U_i := U.filter (fun S : Slice n r => i ∈ S.val)
  let A_ij := U.filter (fun S : Slice n r => j ∈ S.val ∧ i ∉ S.val)
  let B_ij := U.filter (fun S : Slice n r => i ∈ S.val ∧ j ∉ S.val)
  let Both := U.filter (fun S : Slice n r => i ∈ S.val ∧ j ∈ S.val)

  -- |U_j| = |A_ij| + |Both|
  have hUj_decomp : U_j.card = A_ij.card + Both.card := by
    have hUj_eq : U_j = A_ij ∪ Both := by
      ext S
      constructor
      · intro hS
        have hSU := (Finset.mem_filter.mp hS).1
        have hj := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_union]
        by_cases hi : i ∈ S.val
        · right; exact Finset.mem_filter.mpr ⟨hSU, hi, hj⟩
        · left; exact Finset.mem_filter.mpr ⟨hSU, hj, hi⟩
      · intro h
        rw [Finset.mem_union] at h
        rcases h with ha | hb
        · have ⟨hSU, hj, _⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨hSU, hj⟩
        · have ⟨hSU, _, hj⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hSU, hj⟩
    have hdisjoint : Disjoint A_ij Both := by
      rw [Finset.disjoint_iff_ne]
      intro S hS T hT hST
      have ⟨_, _, hi⟩ := Finset.mem_filter.mp hS
      have ⟨_, hiT, _⟩ := Finset.mem_filter.mp hT
      subst hST
      exact hi hiT
    rw [hUj_eq, Finset.card_union_of_disjoint hdisjoint]

  -- |U_i| = |B_ij| + |Both|
  have hUi_decomp : U_i.card = B_ij.card + Both.card := by
    have hUi_eq : U_i = B_ij ∪ Both := by
      ext S
      constructor
      · intro hS
        have hSU := (Finset.mem_filter.mp hS).1
        have hi := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_union]
        by_cases hj : j ∈ S.val
        · right; exact Finset.mem_filter.mpr ⟨hSU, hi, hj⟩
        · left; exact Finset.mem_filter.mpr ⟨hSU, hi, hj⟩
      · intro h
        rw [Finset.mem_union] at h
        rcases h with hb | hboth
        · have ⟨hSU, hi, _⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hSU, hi⟩
        · have ⟨hSU, hi, _⟩ := Finset.mem_filter.mp hboth
          exact Finset.mem_filter.mpr ⟨hSU, hi⟩
    have hdisjoint : Disjoint B_ij Both := by
      rw [Finset.disjoint_iff_ne]
      intro S hS T hT hST
      have ⟨_, _, hj⟩ := Finset.mem_filter.mp hS
      have ⟨_, _, hjT⟩ := Finset.mem_filter.mp hT
      subst hST
      exact hj hjT
    rw [hUi_eq, Finset.card_union_of_disjoint hdisjoint]

  -- Build injection A_ij → B_ij via shift
  have hAB : A_ij.card ≤ B_ij.card := by
    apply Finset.card_le_card_of_injOn (fun S => Slice.shift i j hij S)
    · -- Image lands in B_ij
      intro S hS
      have ⟨hSU, hj, hi⟩ := Finset.mem_filter.mp hS
      apply Finset.mem_filter.mpr
      constructor
      · exact hLC hij hSU
      constructor
      · exact Slice.mem_shift_of_added i j hij S ⟨hj, hi⟩
      · exact Slice.not_mem_shift_of_removed i j hij S ⟨hj, hi⟩
    · -- Injective on A_ij
      intro S₁ hS₁ S₂ hS₂ heq
      have ⟨_, hj₁, hi₁⟩ := Finset.mem_filter.mp hS₁
      have ⟨_, hj₂, hi₂⟩ := Finset.mem_filter.mp hS₂
      exact Slice.shift_injective_applicable ⟨hj₁, hi₁⟩ ⟨hj₂, hi₂⟩ heq

  -- Conclude
  simp only [coordinateDegree]
  rw [hUj_decomp, hUi_decomp]
  omega

/-- Double-counting identity: sum over fibers of indicator times threshold equals
(r-1) times the coordinate degree.

For each coordinate i, ∑_F 1_{i∈F} · T(F) = (r-1) · deg(i).

This follows from counting pairs (F, x) where F is a fiber containing i,
x ∉ F, and F ∪ {x} ∈ U.

**Proof sketch**:
- LHS counts pairs (F, x) with i ∈ F, x ∉ F, F ∪ {x} ∈ U
- Each such pair corresponds to (S, x) where S = F ∪ {x} ∈ U, i ∈ S, x ∈ S, x ≠ i
- Summing over S ∈ U with i ∈ S: each contributes |S \ {i}| = r-1 pairs
- Total = (r-1) * |{S ∈ U : i ∈ S}| = (r-1) * coordinateDegree U i
-/
lemma sum_indicator_fiberCount_at_coord
    {n r : ℕ} (hr : 0 < r) (_hrn : r < n)
    (U : Finset (Slice n r))
    (i : Fin n) :
    ∑ F : Slice n (r - 1),
      (if i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
    = (r - 1 : ℝ) * (coordinateDegree U i : ℝ) := by
  classical
  -- The bijection proof: pairs (F, x) with i ∈ F, x ∉ F, F ∪ {x} ∈ U biject with
  -- pairs (S, x) with S ∈ U, i ∈ S, x ∈ S \ {i}.
  --
  -- For left-compressed U, fiberCount = fiberCount = |{x ∉ F : F ∪ {x} ∈ U}|
  --
  -- LHS = ∑_{F : i ∈ F} fiberCount(F) counts pairs (F, x)
  -- RHS = (r-1) * |{S ∈ U : i ∈ S}| counts pairs (S, y) with y ∈ S \ {i}
  --
  -- These are equal by a bijection: (F, x) ↦ (F ∪ {x}, x)

  -- First, rewrite fiberCount as fiberCount using the characterization
  have h_sum_eq : ∑ F : Slice n (r - 1),
      (if i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
    = ∑ F : Slice n (r - 1),
      (if i ∈ F.val then (fiberCount hr U F : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro F _
    rfl
  rw [h_sum_eq]

  -- The key double-counting identity (bijection proof)
  -- ∑_{F : i ∈ F} fiberCount(F) = (r-1) * |{S ∈ U : i ∈ S}|
  --
  -- This follows because:
  -- - LHS counts pairs (F, x) with i ∈ F, x ∉ F, F ∪ {x} ∈ U
  -- - For each S ∈ U with i ∈ S, there are |S \ {i}| = r-1 such pairs
  --   (namely (S \ {x}, x) for each x ∈ S \ {i})
  -- - The total is (r-1) * coordinateDegree(i)

  -- Step 1: Convert indicator sum to filtered sum
  have h_to_filtered : ∑ F : Slice n (r - 1), (if i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
      = ∑ F ∈ Finset.univ.filter (fun F : Slice n (r-1) => i ∈ F.val), (fiberCount hr U F : ℝ) := by
    rw [← Finset.sum_filter]
  rw [h_to_filtered]

  -- Step 2: Rewrite RHS
  have h_rhs : (r - 1 : ℝ) * (coordinateDegree U i : ℝ) =
      ∑ S ∈ U.filter (fun S => i ∈ S.val), (r - 1 : ℝ) := by
    unfold coordinateDegree
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h_rhs]

  -- Double-counting identity:
  -- LHS counts pairs (F, x) where i ∈ F, x ∉ F, F ∪ {x} ∈ U
  -- RHS counts pairs (S, y) where S ∈ U, i ∈ S, y ∈ S \ {i}
  -- Bijection: (F, x) ↔ (F ∪ {x}, x)
  --
  -- This is a standard combinatorial bijection. For each S ∈ U with i ∈ S,
  -- there are |S \ {i}| = r - 1 elements y that give a valid pair.
  -- Each such pair (S, y) corresponds to exactly one pair (S \ {y}, y)
  -- on the LHS side.

  have h_nat_eq : (∑ F ∈ Finset.univ.filter (fun F : Slice n (r-1) => i ∈ F.val),
      fiberCount hr U F : ℕ) = (U.filter (fun S => i ∈ S.val)).card * (r - 1) := by
    -- LHS counts pairs (F, x) where:
    --   - F : Slice n (r-1) with i ∈ F
    --   - x ∉ F and F ∪ {x} ∈ U
    -- RHS counts pairs (S, y) where:
    --   - S ∈ U with i ∈ S
    --   - y ∈ S \ {i} (there are exactly r-1 such y for each S)

    -- Flatten LHS using card_sigma
    have hL : ∑ F ∈ Finset.univ.filter (fun F : Slice n (r-1) => i ∈ F.val),
        (fiberCount hr U F : ℕ) =
      ((Finset.univ.filter (fun F : Slice n (r-1) => i ∈ F.val)).sigma fun F =>
         (fiberChoices F).attach.filter fun x =>
           fiberMemberOfChoice hr F x ∈ U).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro F _
      unfold fiberCount
      rfl

    -- Flatten RHS using card_sigma
    -- Each S contributes |S.val \ {i}| = r - 1 elements
    have hR : (U.filter (fun S => i ∈ S.val)).card * (r - 1) =
        ((U.filter (fun S => i ∈ S.val)).sigma fun S => S.val.filter (· ≠ i)).card := by
      rw [Finset.card_sigma]
      rw [Finset.sum_const_nat]
      intro S hS
      simp only [Finset.mem_filter] at hS
      have hi_in : i ∈ S.val := hS.2
      have h_card : (S.val.filter (· ≠ i)).card = S.val.card - 1 := by
        rw [Finset.filter_ne']
        exact Finset.card_erase_of_mem hi_in
      rw [h_card, S.property]

    rw [hL, hR]

    -- Define the two sigma finsets
    let LHS := (Finset.univ.filter (fun F : Slice n (r-1) => i ∈ F.val)).sigma fun F =>
      (fiberChoices F).attach.filter fun x =>
        fiberMemberOfChoice hr F x ∈ U
    let RHS := (U.filter (fun S => i ∈ S.val)).sigma fun S => S.val.filter (· ≠ i)

    show LHS.card = RHS.card

    apply Finset.card_bij
      (i := fun p _hp =>
        -- Forward map: (F, x) ↦ (fiberMember(F, x), x)
        let F : Slice n (r - 1) := p.fst
        let xSubtype : {x // x ∈ fiberChoices F} := p.snd
        let x : Fin n := xSubtype.val
        ⟨fiberMemberOfChoice hr F xSubtype, x⟩)

    -- Proof that forward map lands in RHS
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, LHS, RHS] at hp ⊢
      have hi_in_F : i ∈ p.fst.val := hp.1
      have hp2 := hp.2
      simp only [Finset.mem_attach, true_and] at hp2
      have hx_notin_F : p.snd.val ∉ (p.fst : Finset (Fin n)) := fiberChoices_witness p.fst p.snd
      have hS_in_U : fiberMemberOfChoice hr p.fst p.snd ∈ U := hp2
      constructor
      · -- Show fiberMember(F, x) ∈ U and i ∈ fiberMember(F, x)
        constructor
        · exact hS_in_U
        · -- i ∈ F and F ⊆ insert x F = fiberMember(F, x)
          simp only [fiberMemberOfChoice, fiberMember]
          exact Finset.mem_insert_of_mem hi_in_F
      · -- Show x ∈ (fiberMember(F, x)).val.filter (· ≠ i)
        simp only [fiberMemberOfChoice, fiberMember, Finset.mem_insert]
        constructor
        · left; trivial
        · -- x ≠ i because x ∉ F and i ∈ F
          intro hxi
          rw [hxi] at hx_notin_F
          exact hx_notin_F hi_in_F

    -- Proof that forward map is injective
    · intro p₁ hp₁ p₂ hp₂ heq
      have heq_S : fiberMemberOfChoice hr p₁.fst p₁.snd =
        fiberMemberOfChoice hr p₂.fst p₂.snd :=
        congr_arg Sigma.fst heq
      have heq_x : p₁.snd.val = p₂.snd.val := congr_arg Sigma.snd heq

      have h_insert_eq : insert p₁.snd.val p₁.fst.1 = insert p₂.snd.val p₂.fst.1 := by
        simpa [fiberMemberOfChoice, fiberMember] using
          congr_arg (fun s : Slice n r => (s : Finset (Fin n))) heq_S
      rw [heq_x] at h_insert_eq
      have hx_notin_1 : p₂.snd.val ∉ p₁.fst.1 := by
        rw [← heq_x]; exact fiberChoices_witness p₁.fst p₁.snd
      have hx_notin_2 : p₂.snd.val ∉ p₂.fst.1 := fiberChoices_witness p₂.fst p₂.snd
      have h_F_eq : p₁.fst.1 = p₂.fst.1 := finset_insert_inj hx_notin_1 hx_notin_2 h_insert_eq
      have h_fst_eq : p₁.fst = p₂.fst := Subtype.ext h_F_eq
      apply Sigma.subtype_ext h_fst_eq
      exact heq_x

    -- Proof that forward map is surjective
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter, RHS] at hq
      let S : Slice n r := q.fst
      let y : Fin n := q.snd
      have hS_in_U : S ∈ U := hq.1.1
      have hi_in_S : i ∈ S.val := hq.1.2
      have hy_in_S : y ∈ S.val := hq.2.1
      have hy_ne_i : y ≠ i := hq.2.2

      -- Construct F = S \ {y} as a Slice n (r-1)
      have h_card_F : (S.val.erase y).card = r - 1 := by
        have h1 : (S.val.erase y).card + 1 = S.val.card := Finset.card_erase_add_one hy_in_S
        have h2 : S.val.card = r := S.property
        omega
      let F : Slice n (r - 1) := ⟨S.val.erase y, h_card_F⟩

      -- i ∈ F (since i ∈ S and y ≠ i)
      have hi_in_F : i ∈ F.val := by
        simp only [F, Finset.mem_erase]
        exact ⟨hy_ne_i.symm, hi_in_S⟩

      -- y ∉ F
      have hy_notin_F : y ∉ (F : Finset (Fin n)) := by simp [F]

      -- fiberMember(F, y) = S
      have h_fiber_eq : fiberMember hr F y hy_notin_F = S := by
        ext x
        simp only [fiberMember, F]
        constructor
        · intro hx
          cases Finset.mem_insert.mp hx with
          | inl h_eq => exact h_eq ▸ hy_in_S
          | inr h_erase => exact Finset.mem_of_mem_erase h_erase
        · intro hx_in_S
          by_cases h_eq : x = y
          · rw [h_eq]; exact Finset.mem_insert_self y (S.val.erase y)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase_of_ne_of_mem h_eq hx_in_S)

      -- y ∈ fiberChoices F
      have hy_in_choices : y ∈ fiberChoices F := by simp [fiberChoices, F]
      let ySubtype : {x // x ∈ fiberChoices F} := ⟨y, hy_in_choices⟩
      have h_choice_eq : fiberMemberOfChoice hr F ySubtype = S := by
        rw [← fiberMember_eq_fiberMemberOfChoice hr F ySubtype hy_notin_F]
        exact h_fiber_eq

      -- p ∈ LHS
      have hp_in_LHS : (⟨F, ySubtype⟩ : (j : Slice n (r - 1)) × {x // x ∈ fiberChoices j}) ∈ LHS := by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, LHS]
        constructor
        · exact hi_in_F
        · simp only [Finset.mem_attach, true_and]
          rw [h_choice_eq]
          exact hS_in_U

      use ⟨F, ySubtype⟩, hp_in_LHS
      ext1
      · exact h_choice_eq
      · rfl

  -- Convert to real
  have h_cast : (∑ F ∈ Finset.univ.filter (fun F : Slice n (r-1) => i ∈ F.val),
      (fiberCount hr U F : ℝ)) = ((U.filter (fun S => i ∈ S.val)).card : ℝ) * ((r - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, h_nat_eq, Nat.cast_mul]

  rw [h_cast]
  -- Finish: show card * (r-1 : ℕ) : ℝ = ∑ S, (r - 1 : ℝ)
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- (r - 1 : ℕ) : ℝ = (r : ℝ) - 1
  have hr_ge : 1 ≤ r := hr
  rw [Nat.cast_sub hr_ge, Nat.cast_one]

/-- For any fiber F with |F| = r-1, the block complement |A_m \ F| is at least m - (r-1).
This is a deterministic lower bound independent of left-compression. -/
lemma card_block_sdiff_fiber_lb {n r m : ℕ} (hm : m ≤ n)
    (F : Slice n (r-1)) :
    m - (r - 1) ≤ (block n m hm \ F.val).card := by
  -- |A_m ∩ F| ≤ |F| = r - 1
  have h_inter_ub : (block n m hm ∩ F.val).card ≤ r - 1 := by
    calc (block n m hm ∩ F.val).card
        ≤ F.val.card := Finset.card_le_card Finset.inter_subset_right
      _ = r - 1 := F.property
  -- |A_m \ F| = m - |A_m ∩ F|
  have h_sdiff : (block n m hm \ F.val).card + (block n m hm ∩ F.val).card = m := by
    have := Finset.card_sdiff_add_card_inter (block n m hm) F.val
    rw [card_block] at this
    exact this
  omega

/-- **Deterministic min-tail lower bound.**
For any fiber F and threshold t₀, the min-tail min(t₀, |A_m \ F|) is at least
min(t₀, m - r + 1), since |A_m \ F| ≥ m - (r-1) for all fibers. -/
def minTailDet (t₀ : ℝ) (m r : ℕ) : ℝ :=
  min t₀ ((m : ℝ) - (r - 1 : ℕ))

/-- The deterministic bound is a valid lower bound for min(T, |A_m \ F|)
when T ≥ t₀. -/
lemma minTailDet_le_minTail {n r m : ℕ} (hm : m ≤ n) (t₀ : ℝ) (T : ℕ)
    (hT : t₀ ≤ (T : ℝ)) (F : Slice n (r-1)) :
    minTailDet t₀ m r ≤ min (T : ℝ) ((block n m hm \ F.val).card : ℝ) := by
  unfold minTailDet
  have h_card_lb : (m : ℝ) - (r - 1 : ℕ) ≤ ((block n m hm \ F.val).card : ℝ) := by
    have hsub := card_block_sdiff_fiber_lb hm F
    -- Need: (m : ℝ) - (r - 1 : ℕ) ≤ (card : ℝ)
    -- hsub : m - (r - 1) ≤ card (as ℕ)
    have h1 : (m - (r - 1) : ℕ) ≤ (block n m hm \ F.val).card := hsub
    calc (m : ℝ) - (r - 1 : ℕ)
        ≤ ((m - (r - 1) : ℕ) : ℝ) := by
          -- (m : ℝ) - (r-1 : ℕ) ≤ (m - (r-1) : ℕ) : ℝ
          -- This holds because Nat subtraction floors at 0
          by_cases h : r - 1 ≤ m
          · rw [Nat.cast_sub h]
          · push Not at h
            have hsub0 : m - (r - 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt h)
            rw [hsub0]
            simp only [Nat.cast_zero]
            have h1 : (m : ℝ) ≤ (r - 1 : ℕ) := by exact_mod_cast (le_of_lt h)
            linarith
      _ ≤ ((block n m hm \ F.val).card : ℝ) := by exact_mod_cast h1
  -- min(t₀, m - r + 1) ≤ min(T, |A_m \ F|)
  -- Since t₀ ≤ T and (m - r + 1) ≤ |A_m \ F|
  exact min_le_min hT h_card_lb

/--
**Forcing bridge (single block, direct form).**

Let `θ := r/n`, `N := n - r + 1`, fix a block size `m ≥ 1`, and write
```

A_m := block n m hm,
T   := λ F, fiberCount U F.

```
If the (fiber-)average single-block Ξ functional exceeds the acceptance
threshold `(1/θ)·(1+c₀)·μ`, then a singleton bump is forced:
there exists a coordinate `i` with
`conditionalMean (indicator U) i ≥ μ + c₀·μ²`.

This is exactly `bump_of_singleBlock_Xi_large`, packaged with an
explanatory name.
-/
theorem forcing_bridge_single_block
  {n r : ℕ}
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n) :
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  let N : ℕ := n - r + 1
  let A_m := block n m hm
  let T : Slice n (r - 1) → ℕ := fun F => fiberCount hr U F
  ( (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ) + (min (T F) ((A_m \ F.1).card) : ℝ)) )
  >
  (1 / θ) * (1 + c₀) * μ
  → hasSingletonBump U c₀ μ := by
  classical
  intro θ N A_m T hgt
  -- This is exactly `bump_of_singleBlock_Xi_large`.
  exact
    bump_of_singleBlock_Xi_large
      (hr:=hr) (hrn:=hrn)
      (U:=U) (hLC:=hLC) (μ:=μ) (c₀:=c₀) (hc₀:=hc₀)
      (m:=m) (hm_pos:=hm_pos) (hm:=hm) hgt

/--
**Forcing bridge (usable lower-bound form).**

Same setup as above. Suppose you have *any* explicit lower bound `L` on the
scaled Ξ–average such that `L > (1/θ)·(1+c₀)·μ`. Then a singleton bump
exists. This is an immediate corollary of
`forcing_bridge_single_block` using `lt_of_le_of_lt`.
-/
theorem forcing_bridge_from_lowerbound
  {n r : ℕ}
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n)
  (L : ℝ)
  (hLower :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    let N : ℕ := n - r + 1
    let A_m := block n m hm
    let T : Slice n (r - 1) → ℕ := fun F => fiberCount hr U F
    ( (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
        avg (fun F : Slice n (r - 1) =>
          ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ) + (min (T F) ((A_m \ F.1).card) : ℝ)) )
    ≥ L)
  (hGap :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    L > (1 / θ) * (1 + c₀) * μ) :
  hasSingletonBump U c₀ μ := by
  classical
  -- Apply the direct forcing bridge
  apply forcing_bridge_single_block (hr:=hr) (hrn:=hrn)
    (U:=U) (hLC:=hLC) (μ:=μ) (c₀:=c₀) (hc₀:=hc₀)
    (m:=m) (hm_pos:=hm_pos) (hm:=hm)
  -- Chain the inequalities: hGap gives L > RHS, hLower gives LHS ≥ L
  -- We need: LHS > RHS, which follows from RHS < L ≤ LHS
  exact lt_of_lt_of_le hGap hLower

/--
**Forcing bridge (canonical block version).**

Let `θ := r/n` and `N := n - r + 1`. Assume `0 < r < n`, `U` is left-compressed,
and fix a block size `m` with `0 < m ≤ n`.

If the **canonical block** `A_m := block n m hmn` has its Ξ-expression
\[
   \frac{1}{\theta^2 N m}\,
   \mathbb{E}_F\big[|F \cap A_m|\cdot T(F) + \min(T(F), |A_m \setminus F|)\big]
\]
exceeding the bump threshold `(1/θ)(1+c₀)μ`, then `hasSingletonBump` holds.

This is exactly `bump_of_singleBlock_Xi_large`, packaged with a clearer name.
Note: The global avgMinTail expression is NOT equal to this single-block expression
in general. To use this lemma, you must establish a canonical-block Xi bound directly.
-/
lemma forcing_bridge_from_global
  {n r : ℕ}
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n) :
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  let N : ℕ := n - r + 1
  let A_m := block n m hmn
  let T : Slice n (r - 1) → ℕ := fun F => fiberCount hr U F
  -- Canonical block Ξ lower bound scaled above the bump threshold:
  ( (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ) + (min (T F) ((A_m \ F.1).card) : ℝ)) )
  >
  (1 / θ) * (1 + c₀) * μ
  →
  hasSingletonBump U c₀ μ := by
  classical
  intro θ N A_m T hCanonical_gt
  -- This is exactly bump_of_singleBlock_Xi_large
  exact bump_of_singleBlock_Xi_large hr hrn U hLC μ c₀ hc₀ m hm_pos hmn hCanonical_gt

/--
**Violator mass forces a bump (via the forcing bridge).**

Parameters:
* `θ := r/n`, `N := n - r + 1`, `t₀ ∈ ℝ`.
* Let `T(F) := fiberCount U F`.
* Let `violators := { F | t₀ ≤ T(F) }` in `Ω_fib = Slice n (r-1)` and set
  `p := |violators| / |Ω_fib|`.

Hypothesis:
1. `0 < r < n`, `U` left-compressed, and `μ = E[1_U]`.
2. Block size `m` satisfies `0 < m ≤ n`.
3. We have a **numerical gap** with any lower bound `p₀ ≤ p`:
   \[
   \frac{ \frac{m(r-1)}{n}\,(\mu N) \;+\; p₀ \cdot \min(t₀, m - (r-1)) }
        { \theta^2 \, N \, m }
   \;>\; \frac{1}{\theta}\,(1+c_0)\,\mu.
   \]
Then `U` has a **singleton bump** of size `c₀` at mean `μ`.

**Key insight (deterministic bound):** We use `minTailDet t₀ m r = min(t₀, m - (r-1))`
instead of `avgMinTailR`. This is valid because `|A_m \ F| ≥ m - (r-1)` for ALL fibers F,
so on violators `min(T(F), |A_m \ F|) ≥ min(t₀, m - (r-1))` deterministically.

This is the bridge: the mass of fibers above `t₀` pushes the **global**
Ξ-average over `F` and blocks above the threshold that, by
`forcing_bridge_single_block`, guarantees a bump on **some** block,
hence a singleton bump.
-/
lemma violator_mass_forces_bump
  {n r : ℕ}
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ c₀ : ℝ) (hμ : μ = mean (indicator U))
  (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n)
  (t₀ : ℝ)
  -- a certified lower bound on the violator density:
  (p₀ : ℝ) (hp₀_nonneg : 0 ≤ p₀)
  (hp₀ :
    let violators :=
      (Finset.univ : Finset (Slice n (r - 1))).filter
        (fun F => t₀ ≤ (fiberCount hr U F : ℝ))
    ( (violators.card : ℝ) / (Fintype.card (Slice n (r - 1)) : ℝ) ) ≥ p₀)
  -- the numeric inequality using deterministic min-tail bound:
  (h_num :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    let N : ℕ := n - r + 1
    ( ((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ))
      + p₀ * minTailDet t₀ m r)
    / (θ^2 * (N : ℝ) * (m : ℝ))
    > (1 / θ) * (1 + c₀) * μ )
  :
  hasSingletonBump U c₀ μ := by
  classical
  -- ═══════════════════════════════════════════════════════════════════════════
  -- SETUP: Abbreviations and canonical Xi definition
  -- ═══════════════════════════════════════════════════════════════════════════
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  let N : ℕ := n - r + 1
  let Ω := Slice n (r - 1)
  let A_m := block n m hmn
  let TfunNat : Ω → ℕ := fun F => fiberCount hr U F

  have hθ_pos : 0 < θ := by
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hrn
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
    simpa [θ] using (div_pos hr_pos hn_pos)

  have : Nonempty Ω := slice_r_minus_one_nonempty (le_of_lt hrn)

  -- Canonical Xi = E_F[|F ∩ A_m| * T(F) + min(T(F), |A_m \ F|)]
  let XiCanon : ℝ :=
    avg (fun F : Ω =>
      ((F.1 ∩ A_m).card : ℝ) * (TfunNat F : ℝ)
      + (min (TfunNat F) ((A_m \ F.1).card) : ℝ))

  let XiCanonScaled : ℝ := (1 / (θ^2 * (N : ℝ) * (m : ℝ))) * XiCanon

  -- ═══════════════════════════════════════════════════════════════════════════
  -- KEY INEQUALITY: XiCanonScaled ≥ (same numerator as h_num) / (θ²Nm)
  -- ═══════════════════════════════════════════════════════════════════════════
  -- We prove this by splitting XiCanon into intersection + min-tail parts:
  --
  -- XiCanon = E[|F ∩ A_m| * T(F)] + E[min(T(F), |A_m \ F|)]
  --
  -- 1. Intersection term: E[|F ∩ A_m| * T(F)] ≥ (m(r-1)/n)(μN)
  --    via co-monotonicity (Cov(X,Y) ≥ 0 for X=|F∩A_m|, Y=T(F))
  --
  -- 2. Min-tail term: E[min(T(F), |A_m \ F|)] ≥ p₀ * minTailDet(t₀, m, r)
  --    - On violators (T(F) ≥ t₀), we have min(T(F), |A_m \ F|) ≥ min(t₀, |A_m \ F|)
  --    - By deterministic bound: |A_m \ F| ≥ m - (r-1) for ALL fibers
  --    - So min(t₀, |A_m \ F|) ≥ min(t₀, m - (r-1)) = minTailDet(t₀, m, r)
  --    - Averaging over violators (density ≥ p₀) gives the bound

  let g0 : ℝ := minTailDet t₀ m r

  have hXi_lb : XiCanonScaled ≥
      ( ((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) + p₀ * g0 )
      / (θ^2 * (N : ℝ) * (m : ℝ)) := by
    -- Split XiCanon into two terms:
    -- XiCanon = E[intersection] + E[min-tail]
    -- We prove: E[intersection] ≥ (m(r-1)/n)(μN)
    --       and E[min-tail] ≥ p₀ * g0

    -- Part 1: Intersection term lower bound via co-monotonicity
    have intersection_lb :
        avg (fun F : Ω => ((F.1 ∩ A_m).card : ℝ) * (TfunNat F : ℝ))
        ≥ ((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) := by
      -- Co-monotonicity: E[XY] ≥ E[X]E[Y] when X, Y are co-monotone
      -- X(F) = |F ∩ A_m| has E[X] = (r-1)/n * m (hypergeometric mean)
      -- Y(F) = T(F) has E[Y] = μN (by avg_fiberCount_eq_mean_times_N)
      -- The co-monotonicity Cov(X,Y) ≥ 0 follows from left-compression:
      -- both X and Y increase with "small" fibers (low-indexed elements)

      -- Define X and Y for clarity
      let X : Ω → ℝ := fun F => ((F.1 ∩ A_m).card : ℝ)
      let Y : Ω → ℝ := fun F => (TfunNat F : ℝ)

      -- Handle r = 1 case separately (RHS = 0, LHS ≥ 0 trivially)
      by_cases hr_eq_one : r = 1
      · -- r = 1 case: (r-1) = 0, so RHS = 0
        simp only [hr_eq_one, Nat.cast_one, sub_self, mul_zero, zero_div, zero_mul]
        apply avg_nonneg
        intro F
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

      -- r > 1 case: use expected_block_intersection
      have hr_gt_one : 1 < r := Nat.lt_of_le_of_ne
        (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)) (Ne.symm hr_eq_one)
      have hX_avg : avg X = ((r - 1 : ℝ) / (n : ℝ)) * m := by
        -- From expected_block_intersection
        have h := expected_block_intersection m hmn hr_gt_one hrn
        -- h : avg (fun F => |F.val ∩ block n m hmn|) = (r-1)/n * m
        -- We need to show X = that function
        have heq : X = (fun F : Ω => (Finset.card (F.val ∩ block n m hmn) : ℝ)) := by
          funext F
          -- A_m = block n m hmn by definition
          rfl
        rw [heq]
        exact h

      -- Step 2: E[Y] = μ * N
      have hY_avg : avg Y = μ * (N : ℝ) := by
        have h := avg_fiberCount_eq_mean_times_N hr hrn U μ hμ N rfl
        simp only [Y, TfunNat]
        exact h

      -- Step 3: Co-monotonicity bound: E[XY] ≥ E[X] * E[Y]
      -- This is the Chebyshev sum inequality for co-monotone functions.
      --
      -- MATHLIB LEMMAS AVAILABLE:
      -- • `Monovary.sum_mul_sum_le_card_mul_sum` (Mathlib.Algebra.Order.Chebyshev):
      --     (∑ i, f i) * ∑ i, g i ≤ card * ∑ i, f i * g i
      --   Dividing by card² gives: avg f * avg g ≤ avg (f * g)
      --
      -- • `Monovary` definition (Mathlib.Order.Monotone.Monovary):
      --     def Monovary (f : ι → α) (g : ι → β) : Prop :=
      --       ∀ ⦃i j⦄, g i < g j → f i ≤ f j
      --
      -- • `Monotone.monovary`: If f, g both monotone w.r.t. same order, then Monovary f g
      --
      -- PROOF STRATEGY:
      -- 1. Define dominance order on Ω: F ≤ F' iff F is "lexicographically smaller"
      --    (contains smaller-indexed elements)
      -- 2. Show X is monotone: more small elements → larger |F ∩ A_m|
      -- 3. Show Y is monotone for left-compressed U: uses fiber threshold structure
      -- 4. Apply Monotone.monovary to get Monovary X Y
      -- 5. Apply Monovary.sum_mul_sum_le_card_mul_sum and divide by card²
      --
      have hcov_nonneg : avg (fun F => X F * Y F) ≥ avg X * avg Y := by
        -- PROOF via coordinate degree framework:
        -- 1. Express E[XY] = ((r-1)/|Ω|) * Σ_{i∈A_m} deg(i)  via double-counting
        -- 2. deg is antitone under left-compression
        -- 3. Prefix of antitone sequence has avg ≥ global avg
        -- 4. Combine with E[X] = (r-1)m/n and E[Y] = μN

        -- Define coordinate degree function for U
        let deg : Fin n → ℕ := fun i => coordinateDegree U i

        -- Step A: Express avg(XY) via coordinate degrees
        -- E[XY] = (1/|Ω|) Σ_F Σ_{i∈F∩A_m} T(F)
        --       = (1/|Ω|) Σ_{i∈A_m} Σ_F 1_{i∈F} T(F)
        --       = (1/|Ω|) Σ_{i∈A_m} (r-1) deg(i)
        have hEXY_eq : avg (fun F => X F * Y F) =
            (1 / Fintype.card Ω : ℝ) * ∑ i ∈ A_m,
              (r - 1 : ℝ) * (deg i : ℝ) := by
          -- Expand X F * Y F = (Σ_{i∈F∩A_m} 1) * T(F) = Σ_{i∈A_m} 1_{i∈F} * T(F)
          have expand_prod : ∀ F : Ω, ((F.1 ∩ A_m).card : ℝ) * (fiberCount hr U F : ℝ)
              = ∑ i ∈ A_m, if i ∈ F.val then (fiberCount hr U F : ℝ) else 0 := by
            intro F
            -- (F.1 ∩ A_m).card = |{i ∈ A_m : i ∈ F}| via filter rewrite
            have h1 : ((F.1 ∩ A_m).card : ℝ) =
                ∑ i ∈ A_m, if i ∈ F.val then (1 : ℝ) else 0 := by
              have h_inter_comm : F.1 ∩ A_m = A_m ∩ F.1 := Finset.inter_comm F.1 A_m
              have h_filter : A_m ∩ F.1 = A_m.filter (· ∈ F.val) := by
                ext x; simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
              have h_sum : (∑ i ∈ A_m, if i ∈ F.val then (1 : ℝ) else 0) =
                  (A_m.filter (· ∈ F.val)).card := by
                simp only [← Finset.sum_boole]
              rw [h_sum, ← h_filter, ← h_inter_comm]
            rw [h1, Finset.sum_mul]
            congr 1
            ext i
            split_ifs with hi
            · ring
            · ring
          have h_sum_expand : ∑ F, ((F.1 ∩ A_m).card : ℝ) * (fiberCount hr U F : ℝ)
              = ∑ F, ∑ i ∈ A_m, if i ∈ F.val then (fiberCount hr U F : ℝ) else 0 := by
            congr 1; ext F; exact expand_prod F
          have h_sum_double_count : ∑ i ∈ A_m, ∑ F : Ω, (if i ∈ F.val then (fiberCount hr U F : ℝ) else 0)
              = ∑ i ∈ A_m, (r - 1 : ℝ) * (deg i : ℝ) := by
            congr 1
            ext i
            exact sum_indicator_fiberCount_at_coord hr hrn U i
          -- Chain the equalities: avg f = (∑ F, f F) / |Ω| = (1/|Ω|) * (∑ F, f F)
          unfold avg
          rw [div_eq_mul_inv, mul_comm, one_div]
          congr 1
          rw [h_sum_expand, Finset.sum_comm, h_sum_double_count]

        -- Step B: Degree sequence is antitone
        have hdeg_antitone : ∀ {i j : Fin n}, i ≤ j →
            (deg j : ℝ) ≤ (deg i : ℝ) := by
          intro i j hij
          by_cases h : i = j
          · subst h; rfl
          · have hlt : i < j := lt_of_le_of_ne hij h
            exact_mod_cast deg_antitone_leftCompressed hr U hLC hlt

        -- Step C: Prefix sum inequality
        -- Σ_{i<m} deg(i) ≥ (m/n) Σ_{i<n} deg(i)
        have hprefix : ∑ i ∈ A_m, (deg i : ℝ) ≥
            (m : ℝ) / (n : ℝ) * ∑ i : Fin n, (deg i : ℝ) := by
          -- Handle m = 0 case: both sides are 0
          by_cases hm_zero : m = 0
          · subst hm_zero
            simp only [Nat.cast_zero, zero_div, zero_mul]
            have h_block_empty : A_m = ∅ := by
              simp only [A_m, block]
              ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_exists]
              intro j
              exact Fin.elim0 j
            rw [h_block_empty]
            simp

          have hm_pos' : 0 < m := Nat.pos_of_ne_zero hm_zero

          -- Step 1: Convert sum over A_m to sum over Fin m
          -- A_m = block n m hmn = image of Fin.castLE over Fin m
          have h_sum_block : ∑ i ∈ A_m, (deg i : ℝ) =
              ∑ j : Fin m, (deg (Fin.castLE hmn j) : ℝ) := by
            simp only [A_m, block]
            rw [Finset.sum_image]
            intro j₁ _ j₂ _ heq
            exact Fin.castLE_injective hmn heq

          -- Step 2: Apply avg_prefix_antitone_cast
          -- Setting m' = n gives: (prefix avg over m) ≥ (avg over n)
          have havg_ge := avg_prefix_antitone_cast
            (a := fun i : Fin n => (deg i : ℝ))
            (hm_pos := hm_pos')
            (hmm' := hmn)
            (hm' := le_refl n)
            (mono := fun {i j} hij => hdeg_antitone hij)

          -- havg_ge says: (∑_{j<m} deg(castLE j)) / m ≥ (∑_{i<n} deg(castLE i)) / n
          -- Simplify RHS using castLE (le_refl n) = id
          have h_rhs_simp : (∑ i : Fin n, (deg (Fin.castLE (le_refl n) i) : ℝ)) =
              ∑ i : Fin n, (deg i : ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            rfl

          -- Now convert the inequality to the form we need
          rw [h_sum_block]
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hrn
          have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos'

          -- havg_ge: prefix_sum / m ≥ total_sum / n
          -- We need: prefix_sum ≥ (m/n) * total_sum
          -- Multiply both sides by m: prefix_sum ≥ (m/n) * total_sum
          have h_ineq : (∑ j : Fin m, (deg (Fin.castLE hmn j) : ℝ)) / m ≥
              (∑ i : Fin n, (deg i : ℝ)) / n := by
            calc (∑ j : Fin m, (deg (Fin.castLE hmn j) : ℝ)) / m
                = (∑ j : Fin m, (deg (Fin.castLE (le_trans hmn (le_refl n)) j) : ℝ)) / m := by rfl
              _ ≥ (∑ i : Fin n, (deg (Fin.castLE (le_refl n) i) : ℝ)) / n := havg_ge
              _ = (∑ i : Fin n, (deg i : ℝ)) / n := by rw [h_rhs_simp]

          -- Convert division inequality to multiplication form
          calc ∑ j : Fin m, (deg (Fin.castLE hmn j) : ℝ)
              = ((∑ j : Fin m, (deg (Fin.castLE hmn j) : ℝ)) / m) * m := by
                  field_simp
              _ ≥ ((∑ i : Fin n, (deg i : ℝ)) / n) * m := by
                  apply mul_le_mul_of_nonneg_right h_ineq (le_of_lt hm_pos_r)
              _ = (m : ℝ) / (n : ℝ) * ∑ i : Fin n, (deg i : ℝ) := by ring

        -- Step D: Sum of degrees = r * |U|
        have hdeg_sum : ∑ i : Fin n, (deg i : ℝ) = (r : ℝ) * (U.card : ℝ) := by
          simp only [deg]
          rw [← Nat.cast_sum, sum_coordinateDegree_eq, Nat.cast_mul]

        -- Step E: Relate to E[X] * E[Y]
        -- E[X] = (r-1)/n * m, E[Y] = μ * N = |U|/|Ω| * N
        -- E[X] * E[Y] = ((r-1)m/n) * (|U|N/|Ω|)
        -- Goal: E[XY] ≥ E[X] * E[Y]

        -- From hEXY_eq:
        -- E[XY] = (1/|Ω|) * (r-1) * Σ_{i∈A_m} deg(i)
        -- From hprefix:
        -- Σ_{i∈A_m} deg(i) ≥ (m/n) * r * |U|

        calc avg (fun F => X F * Y F)
            = (1 / Fintype.card Ω : ℝ) * ∑ i ∈ A_m, (r - 1 : ℝ) * (deg i : ℝ) := hEXY_eq
          _ = (1 / Fintype.card Ω : ℝ) * (r - 1 : ℝ) * ∑ i ∈ A_m, (deg i : ℝ) := by
              rw [← Finset.mul_sum]; ring
          _ ≥ (1 / Fintype.card Ω : ℝ) * (r - 1 : ℝ) * ((m : ℝ) / (n : ℝ) * ∑ i : Fin n, (deg i : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hprefix
              apply mul_nonneg
              · apply div_nonneg
                · exact zero_le_one
                · exact Nat.cast_nonneg _
              · have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_of_lt hr_gt_one)
                linarith
          _ = (1 / Fintype.card Ω : ℝ) * (r - 1 : ℝ) * ((m : ℝ) / (n : ℝ) * ((r : ℝ) * (U.card : ℝ))) := by
              rw [hdeg_sum]
          _ = ((r - 1 : ℝ) / (n : ℝ)) * (m : ℝ) * ((r : ℝ) * (U.card : ℝ) / Fintype.card Ω) := by ring
          _ = avg X * avg Y := by
              rw [hX_avg, hY_avg]
              -- Need to show:
              -- ((r-1)/n) * m * (r * |U| / |Ω|) = ((r-1)/n * m) * (μ * N)
              -- where Ω = Slice n (r-1), μ = |U| / |Slice n r|, N = n - r + 1
              --
              -- This reduces to: r / |Slice n (r-1)| = N / |Slice n r|
              -- i.e., r * |Slice n r| = N * |Slice n (r-1)|
              -- which is slice_card_ratio

              -- First, express μ in terms of U.card
              have hμ_eq : μ = (U.card : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
                rw [hμ]
                unfold mean avg indicator
                simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
                simp only [nsmul_eq_mul, mul_one]

              -- Key identity: r * |Slice n r| = N * |Slice n (r-1)|
              have h_ratio := slice_card_ratio hr (le_of_lt hrn)
              -- h_ratio : r * |Slice n r| = (n - r + 1) * |Slice n (r-1)|

              have hN_eq : (N : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
                simp only [N]
                have h1 : n - r + 1 = (n - r) + 1 := rfl
                rw [h1, Nat.cast_add, Nat.cast_one]
                rw [Nat.cast_sub (le_of_lt hrn)]

              have hΩ_card : Fintype.card Ω = Fintype.card (Slice n (r - 1)) := rfl

              -- Positivity lemmas
              have h_card_Ω_pos : (0 : ℝ) < Fintype.card Ω := by
                rw [hΩ_card]
                exact slice_r_minus_one_card_pos (le_of_lt hrn)
              have h_card_r_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
                have := card_slice_pos (le_of_lt hrn)
                exact Nat.cast_pos.mpr this

              -- Direct computation: show r * |U| / |Ω| = μ * N
              -- where μ = |U| / |Slice n r| and |Ω| = |Slice n (r-1)|
              -- So we need r / |Slice n (r-1)| = N / |Slice n r|
              -- i.e., r * |Slice n r| = N * |Slice n (r-1)|
              -- which is h_ratio

              have h_key : (r : ℝ) * (U.card : ℝ) / (Fintype.card Ω : ℝ) =
                  (U.card : ℝ) / (Fintype.card (Slice n r) : ℝ) * ((n : ℝ) - (r : ℝ) + 1) := by
                rw [hΩ_card]
                have h_denom1_ne : (Fintype.card (Slice n (r - 1)) : ℝ) ≠ 0 :=
                  ne_of_gt h_card_Ω_pos
                have h_denom2_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 :=
                  ne_of_gt h_card_r_pos
                -- From h_ratio: r * |Slice n r| = (n - r + 1) * |Slice n (r-1)|
                -- We want: r * |U| / |Slice n (r-1)| = |U| / |Slice n r| * (n - r + 1)
                -- Cross-multiply: r * |U| * |Slice n r| = |U| * (n - r + 1) * |Slice n (r-1)|
                -- Simplify using h_ratio
                rw [div_mul_eq_mul_div, div_eq_div_iff h_denom1_ne h_denom2_ne]
                -- Goal: r * |U| * |Slice n r| = |U| * (n - r + 1) * |Slice n (r-1)|
                calc (r : ℝ) * (U.card : ℝ) * (Fintype.card (Slice n r) : ℝ)
                    = (U.card : ℝ) * ((r : ℝ) * (Fintype.card (Slice n r) : ℝ)) := by ring
                  _ = (U.card : ℝ) * (((n : ℝ) - (r : ℝ) + 1) * (Fintype.card (Slice n (r - 1)) : ℝ)) := by
                      rw [h_ratio]
                  _ = (U.card : ℝ) * ((n : ℝ) - (r : ℝ) + 1) * (Fintype.card (Slice n (r - 1)) : ℝ) := by ring

              rw [hμ_eq, hN_eq, h_key]

      -- Step 4: Conclude
      calc avg (fun F => ((F.1 ∩ A_m).card : ℝ) * (TfunNat F : ℝ))
          = avg (fun F => X F * Y F) := rfl
        _ ≥ avg X * avg Y := hcov_nonneg
        _ = ((r - 1 : ℝ) / (n : ℝ)) * m * (μ * (N : ℝ)) := by rw [hX_avg, hY_avg]
        _ = ((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) := by ring

    -- Part 2: Deterministic min-tail lower bound on violators
    have mintail_lb :
        avg (fun F : Ω => (min (TfunNat F) ((A_m \ F.1).card) : ℝ))
        ≥ p₀ * g0 := by
      -- On a violator, T(F) ≥ t₀. The deterministic estimate
      -- |A_m \ F| ≥ m - (r-1) gives minTailDet t₀ m r ≤ minTail F
      -- via minTailDet_le_minTail (using hmn). Average this pointwise bound
      -- over violators and use their density lower bound p₀.

      -- Define the violator set
      let violators := (Finset.univ : Finset Ω).filter (fun F => t₀ ≤ (TfunNat F : ℝ))
      let violator_density := (violators.card : ℝ) / (Fintype.card Ω : ℝ)

      -- hp₀ says violator_density ≥ p₀
      have h_viol_density : violator_density ≥ p₀ := by
        have h := hp₀
        simp only [violators, violator_density]
        convert h using 2

      -- The min-tail function
      let minTail : Ω → ℝ := fun F => (min (TfunNat F) ((A_m \ F.1).card) : ℝ)

      -- Nonnegativity of minTail
      have h_minTail_nonneg : ∀ F, 0 ≤ minTail F := by
        intro F
        simp only [minTail]
        exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

      -- Key structural lemma: decompose the average into violator and non-violator parts
      -- avg(minTail) = violator_density * avgOn(violators, minTail)
      --              + (1 - violator_density) * avgOn(non-violators, minTail)
      -- Since minTail ≥ 0, we have:
      -- avg(minTail) ≥ violator_density * avgOn(violators, minTail)

      -- On violators, we have T(F) ≥ t₀, so:
      -- min(T(F), |A_m \ F|) ≥ min(t₀, |A_m \ F|)

      -- The target g0 is minTailDet t₀ m r, not avgMinTailR.
      -- The proof uses the deterministic bound on each violator; no concentration
      -- estimate, good-fiber event, or error term is required.

      -- Part A: Violator contribution lower bound
      -- avg(minTail) ≥ p₀ * (lower bound on avgOn(violators, minTail))

      -- The average over all fibers is at least the violator density times
      -- the minimum value on violators (for a nonnegative function)
      -- More precisely:
      -- avg(minTail) = (1/|Ω|) * Σ_F minTail(F)
      --              ≥ (1/|Ω|) * Σ_{F ∈ violators} minTail(F)
      --              = violator_density * avgOn(violators, minTail)

      have h_avg_lb_violators :
          avg minTail ≥ violator_density * avgOn violators minTail := by
        -- avg(f) ≥ density(S) * avgOn(S, f) for nonnegative f
        unfold avg avgOn
        simp only [violator_density]
        by_cases hv : violators.card = 0
        · -- If no violators, the bound is trivially 0 ≤ avg
          simp [hv]
          apply div_nonneg
          · apply Finset.sum_nonneg
            intro F _
            exact h_minTail_nonneg F
          · exact Nat.cast_nonneg _
        · -- violators nonempty
          simp [hv]
          -- Need: Σ_all / |Ω| ≥ (|V|/|Ω|) * (Σ_V / |V|)
          --     = Σ_V / |Ω|
          -- This is: Σ_all ≥ Σ_V, which holds since minTail ≥ 0
          have h_sum_lb : (∑ F ∈ violators, minTail F) ≤ (∑ F, minTail F) := by
            -- The sum over a subset is at most the sum over all (for nonneg f)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.subset_univ violators
            · intro F _ _
              exact h_minTail_nonneg F
          have hcard_pos : 0 < (Fintype.card Ω : ℝ) :=
            slice_r_minus_one_card_pos (le_of_lt hrn)
          -- Σ_V / |Ω| ≤ Σ_all / |Ω|
          exact div_le_div_of_nonneg_right h_sum_lb (le_of_lt hcard_pos)

      -- Part B: Lower bound on avgOn(violators, minTail)
      -- On each violator F, we have:
      --   minTail(F) = min(T(F), |A_m \ F|) ≥ min(t₀, |A_m \ F|)
      -- since T(F) ≥ t₀ on violators.

      -- The deterministic estimate |A_m \ F| >= m - (r-1), together with
      -- T(F) >= t₀ on violators, gives minTailDet(t₀,m,r) <= minTail(F).
      -- The proof below uses minTailDet_le_minTail with hmn; it applies for
      -- every real t₀ and requires no comparison with avgMinTailR.

      -- Pointwise bound on violators: min(T, |A_m \ F|) ≥ min(t₀, |A_m \ F|)
      have h_violator_pointwise : ∀ F ∈ violators,
          minTail F ≥ min t₀ ((A_m \ F.1).card : ℝ) := by
        intro F hF
        simp only [minTail]
        -- F is a violator means t₀ ≤ T(F)
        have hT_ge : t₀ ≤ (TfunNat F : ℝ) := by
          simp only [violators, Finset.mem_filter] at hF
          exact hF.2
        -- min(T, k) ≥ min(t₀, k) when T ≥ t₀
        have : (min (TfunNat F) ((A_m \ F.1).card) : ℝ) ≥
               min t₀ ((A_m \ F.1).card : ℝ) := by
          apply min_le_min hT_ge (le_refl _)
        exact this

      -- Upper bound: minTailDet(t₀) ≤ max(t₀, 0)
      have h_minTailDet_le_t : g0 ≤ max t₀ 0 := by
        -- minTailDet t₀ m r = min t₀ (m - (r-1)) ≤ t₀ ≤ max t₀ 0
        simp only [g0]
        calc minTailDet t₀ m r
            ≤ t₀ := min_le_left t₀ _
          _ ≤ max t₀ 0 := le_max_left t₀ 0

      -- Average the deterministic pointwise bound over the violator set,
      -- then use its density lower bound p₀.

      -- Final assembly: combine the bounds
      calc avg minTail
          ≥ violator_density * avgOn violators minTail := h_avg_lb_violators
        _ ≥ p₀ * avgOn violators minTail := by
            -- violator_density ≥ p₀ and avgOn is nonnegative
            by_cases hv : violators.card = 0
            · simp [avgOn, hv]
            · have h_avgOn_nonneg : avgOn violators minTail ≥ 0 := by
                unfold avgOn
                simp [hv]
                apply div_nonneg
                · apply Finset.sum_nonneg
                  intro F hF
                  exact h_minTail_nonneg F
                · exact Nat.cast_nonneg _
              apply mul_le_mul_of_nonneg_right h_viol_density h_avgOn_nonneg
        _ ≥ p₀ * g0 := by
            -- If p₀ = 0 the bound is immediate. Otherwise the violator set is
            -- nonempty, and minTailDet_le_minTail bounds each term below by g0.
            -- Averaging gives the result without a restriction t₀ ≤ m-r+1.
            by_cases hp₀_zero : p₀ = 0
            · simp [hp₀_zero]
            · -- p₀ > 0
              have hp₀_pos : 0 < p₀ := by
                cases' (hp₀_nonneg.lt_or_eq) with h h
                · exact h
                · exact absurd h.symm hp₀_zero
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hp₀_pos)
              -- Need: avgOn violators minTail ≥ g0
              -- Use minTailDet_le_minTail and avgOn_ge_of_forall_ge

              -- Step 1: violators is nonempty (since p₀ > 0 and violator_density ≥ p₀)
              have hv_nonempty : violators.Nonempty := by
                by_contra hv_empty
                rw [Finset.not_nonempty_iff_eq_empty] at hv_empty
                simp only [violator_density, hv_empty, Finset.card_empty,
                  Nat.cast_zero, zero_div] at h_viol_density
                linarith

              -- Step 2: For each F ∈ violators, g0 ≤ minTail F
              have h_pointwise_lb : ∀ F ∈ violators, g0 ≤ minTail F := by
                intro F hF
                simp only [minTail, g0]
                -- F is a violator means t₀ ≤ T(F)
                have hT_ge : t₀ ≤ (TfunNat F : ℝ) := by
                  simp only [violators, Finset.mem_filter] at hF
                  exact hF.2
                -- Apply minTailDet_le_minTail
                exact minTailDet_le_minTail hmn t₀ (TfunNat F) hT_ge F

              -- Step 3: Apply avgOn_ge_of_forall_ge
              exact avgOn_ge_of_forall_ge violators hv_nonempty minTail g0 h_pointwise_lb

    -- Combine the two bounds
    have denom_pos : 0 < θ^2 * (N : ℝ) * (m : ℝ) := by
      have Npos : 0 < (N : ℝ) := N_pos_of_r_lt_n (N:=N) (hrn:=hrn) (hN:=rfl)
      have mpos : 0 < (m : ℝ) := by exact_mod_cast hm_pos
      exact mul_pos (mul_pos (sq_pos_of_pos hθ_pos) Npos) mpos

    -- XiCanon = E[intersection] + E[min-tail] ≥ intersection_lb + mintail_lb
    have XiCanon_lb : XiCanon ≥
        ((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) + p₀ * g0 := by
      -- XiCanon = avg (intersection + min-tail)
      --         = avg intersection + avg min-tail  (by linearity)
      --         ≥ intersection_lb + mintail_lb
      have linearity : XiCanon =
          avg (fun F : Ω => ((F.1 ∩ A_m).card : ℝ) * (TfunNat F : ℝ))
          + avg (fun F : Ω => (min (TfunNat F) ((A_m \ F.1).card) : ℝ)) := by
        simp only [XiCanon, avg]
        rw [← add_div]
        congr 1
        rw [← Finset.sum_add_distrib]
      rw [linearity]
      exact add_le_add intersection_lb mintail_lb

    -- Scale by 1/(θ²Nm)
    calc XiCanonScaled
        = (1 / (θ^2 * (N : ℝ) * (m : ℝ))) * XiCanon := rfl
      _ ≥ (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
            (((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) + p₀ * g0) := by
          apply mul_le_mul_of_nonneg_left XiCanon_lb
          apply one_div_nonneg.mpr (le_of_lt denom_pos)
      _ = (((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) + p₀ * g0)
            / (θ^2 * (N : ℝ) * (m : ℝ)) := by ring

  -- ═══════════════════════════════════════════════════════════════════════════
  -- COMBINE: h_num + hXi_lb → XiCanonScaled > threshold
  -- ═══════════════════════════════════════════════════════════════════════════

  -- h_num says: (numerator) / (θ²Nm) > (1/θ)(1+c₀)μ
  -- hXi_lb says: XiCanonScaled ≥ (numerator) / (θ²Nm)
  -- Therefore: XiCanonScaled > (1/θ)(1+c₀)μ

  have hXi_gt : XiCanonScaled > (1 / θ) * (1 + c₀) * μ := by
    have h_num' : (1 / θ) * (1 + c₀) * μ <
        (((m : ℝ) * (r - 1 : ℝ) / (n : ℝ)) * (μ * (N : ℝ)) + p₀ * g0)
        / (θ^2 * (N : ℝ) * (m : ℝ)) := by
      convert h_num
    exact lt_of_lt_of_le h_num' hXi_lb

  -- ═══════════════════════════════════════════════════════════════════════════
  -- APPLY forcing_bridge_single_block
  -- ═══════════════════════════════════════════════════════════════════════════
  exact forcing_bridge_single_block hr hrn U hLC μ c₀ hc₀ m hm_pos hmn hXi_gt

end Slice.UniqueTester
