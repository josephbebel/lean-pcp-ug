import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Finset.Image
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Fintype.Powerset
import Slice.Basic
import Probability.Average.Basic
import Slice.Fiber.Choices
import Slice.Fiber.Member
import Slice.Fiber.MemberChoice

/-!
# Fiber decomposition of the Johnson slice

We decompose the Johnson slice `Ω(n,m)` by fixing an `(m-1)`-subset `F` (the "fiber base")
and varying the additional element `x ∈ Fin n \ F`. Each fiber has size `N = n - m + 1`.

The fiber statistic `fiberCount U F` counts the members of `U` in the fiber over `F`; boundary
edges, the mean and the energy of `1_U` are all expressed through it. This file defines it,
proves the double-counting identity `∑_F fiberCount U F = |U| · m`, and bounds it by `N`.
-/

namespace Slice
open Probability
noncomputable section

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- The fiber count `s_U(F)`: the number of members `F ∪ {x}` of the fiber over `F` that lie in
`U`.

For a left-compressed family `U`, `F ∪ {x} ∈ U` exactly when the rank of `x` among the fiber
choices is below `fiberCount hm U F` (`leftCompressed_threshold_characterization`). -/
def fiberCount (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) : ℕ := by
  classical
  exact ((fiberChoices F).attach.filter fun x =>
    fiberMember hm F x.1 (fiberChoices_witness F x) ∈ U).card

/-- The fiber count is at most the number of fiber choices. -/
lemma fiberCount_le (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    fiberCount hm U F ≤ (fiberChoices F).card := by
  classical
  unfold fiberCount
  have hle :=
    Finset.card_filter_le (s := (fiberChoices F).attach)
      (p := fun x => fiberMemberOfChoice hm F x ∈ U)
  rw [Finset.card_attach] at hle
  convert hle using 1
  congr 1

/-- Double counting: the sum over fiber bases `F` of the number of choices `x` with
`F ∪ {x} ∈ U` equals `∑_{S ∈ U} |S|`.

The pairs `(F, x)` with `F ∪ {x} ∈ U` correspond bijectively to pairs `(S, a)` with `S ∈ U` and
`a ∈ S`, via `(F, x) ↦ (F ∪ {x}, x)` with inverse `(S, a) ↦ (S \ {a}, a)`. -/
lemma sum_fiberCount_bij (hm : 0 < m) (U : Finset (Slice n m)) :
    (∑ F : Slice n (m - 1),
      ((fiberChoices F).attach.filter fun x =>
        fiberMemberOfChoice hm F x ∈ U).card)
      = U.sum fun S => S.1.card := by
  classical
  -- Count both sides as sigma finsets and match them by `(F, x) ↦ (F ∪ {x}, x)`.

  have hL : ∑ F : Slice n (m - 1),
      ((fiberChoices F).attach.filter fun x =>
        fiberMemberOfChoice hm F x ∈ U).card
    = ((Finset.univ : Finset (Slice n (m - 1))).sigma fun F =>
         (fiberChoices F).attach.filter fun x =>
           fiberMemberOfChoice hm F x ∈ U).card := by
    simp [Finset.card_sigma]

  have hR : U.sum (fun S => S.1.card) =
      (U.sigma fun S => S.1).card := by
    simp [Finset.card_sigma]

  rw [hL, hR]

  let LHS := (Finset.univ : Finset (Slice n (m - 1))).sigma fun F =>
    (fiberChoices F).attach.filter fun x =>
      fiberMemberOfChoice hm F x ∈ U
  let RHS := U.sigma fun S => S.1

  show LHS.card = RHS.card

  apply Finset.card_bij
    (i := fun p hp =>
      -- The forward map `(F, x) ↦ (F ∪ {x}, x)`.
      let F : Slice n (m - 1) := p.fst
      let xSubtype : {x // x ∈ fiberChoices F} := p.snd
      let x : Fin n := xSubtype.val
      ⟨fiberMemberOfChoice hm F xSubtype, x⟩)

  -- The image is a pair `(S, a)` with `S ∈ U` and `a ∈ S`.
  · intro p hp
    simp only [Finset.mem_sigma, LHS, RHS] at hp ⊢
    let F : Slice n (m - 1) := p.fst
    let xSubtype : {x // x ∈ fiberChoices F} := p.snd
    let x : Fin n := xSubtype.val
    constructor
    · have : p.snd ∈ (fiberChoices F).attach.filter fun y =>
        fiberMemberOfChoice hm F y ∈ U := hp.2
      exact (Finset.mem_filter.mp this).2
    · simp [fiberMemberOfChoice, fiberMember]

  -- Injectivity: `x₁ = x₂` and `F₁ ∪ {x} = F₂ ∪ {x}` with `x ∉ F₁`, `x ∉ F₂` give
  -- `F₁ = F₂`.
  · intro p₁ hp₁ p₂ hp₂ heq
    have heq_S : fiberMemberOfChoice hm p₁.fst p₁.snd =
      fiberMemberOfChoice hm p₂.fst p₂.snd :=
      congr_arg Sigma.fst heq
    have heq_x : p₁.snd.val = p₂.snd.val := congr_arg Sigma.snd heq

    have h_insert_eq : insert p₁.snd.val p₁.fst.1 = insert p₂.snd.val p₂.fst.1 := by
      simpa [fiberMemberOfChoice, fiberMember] using
        congr_arg (fun s : Slice n m => (s : Finset (Fin n))) heq_S
    rw [heq_x] at h_insert_eq
    have hx_notin_1 : p₂.snd.val ∉ p₁.fst.1 := by
      rw [← heq_x]
      exact fiberChoices_witness p₁.fst p₁.snd
    have hx_notin_2 : p₂.snd.val ∉ p₂.fst.1 :=
      fiberChoices_witness p₂.fst p₂.snd
    have h_F_eq : p₁.fst.1 = p₂.fst.1 := finset_insert_inj hx_notin_1 hx_notin_2 h_insert_eq
    have h_fst_eq : p₁.fst = p₂.fst := Subtype.ext h_F_eq
    apply Sigma.subtype_ext h_fst_eq
    exact heq_x

  -- Surjectivity: `(S, a)` is the image of `(S \ {a}, a)`.
  · intro q hq
    simp only [Finset.mem_sigma, RHS] at hq
    let S : Slice n m := q.fst
    let a : Fin n := q.snd
    have hS_in_U : S ∈ U := hq.1
    have ha_in_S : a ∈ S.1 := hq.2

    have h_card_F : (S.1.erase a).card = m - 1 := by
      have : (S.1.erase a).card + 1 = S.1.card := Finset.card_erase_add_one ha_in_S
      have : S.1.card = m := S.2
      omega
    let F : Slice n (m - 1) := ⟨S.1.erase a, h_card_F⟩

    have ha_notin_F : a ∉ (F : Finset (Fin n)) := by simp [F]

    have h_fiber_eq : fiberMember hm F a ha_notin_F = S := by
      ext x
      simp only [fiberMember, F]
      constructor
      · intro hx
        cases Finset.mem_insert.mp hx with
        | inl h_eq => exact h_eq ▸ ha_in_S
        | inr h_erase => exact Finset.mem_of_mem_erase h_erase
      · intro hx_in_S
        by_cases h_eq : x = a
        · rw [h_eq]
          exact Finset.mem_insert_self a (S.1.erase a)
        · exact Finset.mem_insert_of_mem (Finset.mem_erase_of_ne_of_mem h_eq hx_in_S)

    have ha_in_choices : a ∈ fiberChoices F := by
      simp [fiberChoices, F]

    let xSubtype : {x // x ∈ fiberChoices F} := ⟨a, ha_in_choices⟩
    have h_choice_eq : fiberMemberOfChoice hm F xSubtype = S := by
      rw [← fiberMember_eq_fiberMemberOfChoice hm F xSubtype ha_notin_F]
      exact h_fiber_eq

    have hp_in_LHS : (⟨F, xSubtype⟩ : (i : Slice n (m - 1)) × {x // x ∈ fiberChoices i}) ∈ LHS := by
      simp only [Finset.mem_sigma, LHS]
      constructor
      · exact Finset.mem_univ F
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        rw [h_choice_eq]
        exact hS_in_U

    use ⟨F, xSubtype⟩, hp_in_LHS
    ext1
    · exact h_choice_eq
    · rfl

/-- The sum of fiber counts over all fiber bases equals `|U| * m`.

Each slice `S ∈ U` appears in exactly `m` fibers (one for each element of `S`
that can be removed to form the fiber base). -/
lemma sum_fiberCount (hm : 0 < m) (U : Finset (Slice n m)) :
    ∑ F : Slice n (m - 1), (fiberCount hm U F : ℕ) = U.card * m := by
  classical
  unfold fiberCount

  change (∑ F : Slice n (m - 1),
    ((fiberChoices F).attach.filter fun x => fiberMemberOfChoice hm F x ∈ U).card) =
      U.card * m
  rw [sum_fiberCount_bij]

  -- Each `S ∈ U` has `m` elements.
  have h_eq : U.sum (fun S => S.1.card) = U.sum (fun _S => m) := by
    apply Finset.sum_congr rfl
    intro S _
    exact S.2

  rw [h_eq, Finset.sum_const]
  simp only [Nat.nsmul_eq_mul, mul_comm]

/-- The `(i, j)`-shift `Slice.shift i j hij` applied to a fiber base, an `(m-1)`-subset of
`Fin n`. -/
def fiberShift (i j : Fin n) (hij : i < j) (F : Slice n (m - 1)) :
    Slice n (m - 1) :=
  Slice.shift i j hij F

/-! ## Fiber count bounds -/

/--
The fiber count is at most the fiber size `N = Fintype.card (Fin n) - (m - 1)`.
-/
lemma fiberCount_le_N (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    fiberCount hm U F ≤ Fintype.card (Fin n) - (m - 1) := by
  have : fiberCount hm U F ≤ (fiberChoices F).card := fiberCount_le hm U F
  rw [card_fiberChoices F] at this
  exact this

lemma fiberCount_le_N_cast (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (fiberCount hm U F : ℝ) ≤ (Fintype.card (Fin n) - (m - 1) : ℕ) := by
  exact Nat.cast_le.mpr (fiberCount_le_N (n := n) (m := m) hm U F)
end
end Slice
