import Hardness.HastadKhot.ProjShrink.Restrict
import Hardness.HastadKhot.ProjShrink.Arith

/-!
# What one group contributes when the next position is decided

Reference: Johan Håstad, *Some optimal inapproximability results*, JACM 48 (2001), Appendix A.

Appendix A gives every group `G` of the current partition the weight `W(G) = d^c`, `d` the number
of distinct projections in `G`, and couples the random variable `X^{j+1} = ∑ W(children)` from
below with a two-valued `Y^{j+1}`: each group contributes a fixed part `w` whatever position is
read, plus a bonus `b` exactly when the read position *separates its two largest classes*.

`exists_split` produces that data for one group, at `ε = 1`.  Taking `w = L^c` and `b = M^c`, where
`L ≥ M` are the sizes of the two largest classes:

* `w ≤ sideSum p S` for every `p` — whichever position is read, one child contains the largest
  class whole;
* `w + b ≤ sideSum p₀ S` for the chosen separating position `p₀` — then one child contains the
  largest class and the *other* contains the second largest;
* `S.card ^ c ≤ w + b/5` — the group's own weight is paid for, since `S.card ≤ L + 7M`
  (`rpow_add_seven_mul_le`).

`p₀` is a *chosen* position, not merely the predicate "`p` separates".  The averaging step
(`chord3`) needs `Y p ≤ W + B` pointwise, which fails if a group is allowed to collect its bonus
at more than one position.
-/

namespace Hardness.HastadKhot

open scoped BigOperators

namespace ProjShrink

variable {u : ℕ}

/-- The weight retained by the two children of `S` when position `p` of block `0` is read. -/
noncomputable def sideSum (p : Fin 3) (S : Finset (Fin (u + 1) → Fin 3 → Bool)) : ℝ :=
  (((side p true S).card : ℝ)) ^ ((1 : ℝ) / 35)
    + (((side p false S).card : ℝ)) ^ ((1 : ℝ) / 35)

theorem rpow_card_mono {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    ((s.card : ℝ)) ^ ((1 : ℝ) / 35) ≤ ((t.card : ℝ)) ^ ((1 : ℝ) / 35) :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (Finset.card_le_card h)) (by norm_num)

theorem rpow_card_nonneg {α : Type*} (s : Finset α) :
    0 ≤ ((s.card : ℝ)) ^ ((1 : ℝ) / 35) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The eight classes of a group other than the largest one number seven. -/
theorem card_erase_univ (a : Fin 3 → Bool) :
    ((Finset.univ.erase a).card) = 7 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  decide

theorem erase_univ_nonempty (a : Fin 3 → Bool) : (Finset.univ.erase a).Nonempty :=
  Finset.card_pos.mp (by rw [card_erase_univ]; norm_num)

/-- **A group is at most its largest class plus seven times its second largest.** -/
theorem card_le_of_two_largest {S : Finset (Fin (u + 1) → Fin 3 → Bool)} {a₁ a₂ : Fin 3 → Bool}
    (ha₂ : ∀ a ∈ Finset.univ.erase a₁, (cls a S).card ≤ (cls a₂ S).card) :
    S.card ≤ (cls a₁ S).card + 7 * (cls a₂ S).card := by
  have hsplit : ∑ a : Fin 3 → Bool, (cls a S).card
      = (cls a₁ S).card + ∑ a ∈ Finset.univ.erase a₁, (cls a S).card :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a₁)).symm
  have htail : ∑ a ∈ Finset.univ.erase a₁, (cls a S).card
      ≤ (Finset.univ.erase a₁).card * (cls a₂ S).card :=
    Finset.sum_le_card_nsmul _ _ _ ha₂
  rw [card_erase_univ] at htail
  rw [card_eq_sum_cls S, hsplit]
  omega

/-- **The two largest classes are separated by some position.** -/
theorem exists_sep {a₁ a₂ : Fin 3 → Bool} (h : a₂ ≠ a₁) : ∃ p, a₁ p ≠ a₂ p :=
  (Function.ne_iff.1 (Ne.symm h)).imp fun _ hp => hp

/-- Whichever position is read, the child containing the largest class already carries `L^c`. -/
theorem le_sideSum (S : Finset (Fin (u + 1) → Fin 3 → Bool)) (a : Fin 3 → Bool) (p : Fin 3) :
    (((cls a S).card : ℝ)) ^ ((1 : ℝ) / 35) ≤ sideSum p S := by
  have hsub := rpow_card_mono (cls_subset_side a p S)
  unfold sideSum
  cases hap : a p
  · rw [hap] at hsub
    have := rpow_card_nonneg (side p true S)
    linarith
  · rw [hap] at hsub
    have := rpow_card_nonneg (side p false S)
    linarith

/-- At a separating position the two children carry `L^c` and `M^c` respectively. -/
theorem add_le_sideSum (S : Finset (Fin (u + 1) → Fin 3 → Bool)) {a₁ a₂ : Fin 3 → Bool}
    {p : Fin 3} (hp : a₁ p ≠ a₂ p) :
    (((cls a₁ S).card : ℝ)) ^ ((1 : ℝ) / 35) + (((cls a₂ S).card : ℝ)) ^ ((1 : ℝ) / 35)
      ≤ sideSum p S := by
  have h1 := rpow_card_mono (cls_subset_side a₁ p S)
  have h2 := rpow_card_mono (cls_subset_side a₂ p S)
  unfold sideSum
  cases hap : a₁ p
  · have hap2 : a₂ p = true := by
      rw [hap] at hp
      exact Bool.eq_true_of_ne_false (Ne.symm hp)
    rw [hap] at h1
    rw [hap2] at h2
    linarith
  · have hap2 : a₂ p = false := by
      rw [hap] at hp
      exact Bool.eq_false_of_ne_true (Ne.symm hp)
    rw [hap] at h1
    rw [hap2] at h2
    linarith

/-- **The coupling data of Appendix A for a single group**, at `ε = 1`.

`w` is what the group retains under every reading, `b` the bonus it retains when the reading
separates its two largest classes, and `p₀` a position that does separate them.  The fourth
conjunct is what makes the whole supermartingale work: a `1/5` share of the bonus already pays for
the group's own weight. -/
theorem exists_split (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    ∃ (w b : ℝ) (p₀ : Fin 3),
      0 ≤ b ∧ b ≤ w ∧ (S.Nonempty → 1 ≤ w) ∧
      ((S.card : ℝ)) ^ ((1 : ℝ) / 35) ≤ w + b / 5 ∧
      (∀ p, w ≤ sideSum p S) ∧ (w + b ≤ sideSum p₀ S) := by
  classical
  obtain ⟨a₁, -, ha₁⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3 → Bool)) (fun a => (cls a S).card)
      ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨a₂, ha₂mem, ha₂⟩ :=
    Finset.exists_max_image (Finset.univ.erase a₁) (fun a => (cls a S).card)
      (erase_univ_nonempty a₁)
  have ha₁' : ∀ a, (cls a S).card ≤ (cls a₁ S).card := fun a => ha₁ a (Finset.mem_univ a)
  have hcount : S.card ≤ (cls a₁ S).card + 7 * (cls a₂ S).card :=
    card_le_of_two_largest ha₂
  obtain ⟨p₀, hp₀⟩ := exists_sep (Finset.ne_of_mem_erase ha₂mem)
  refine ⟨(((cls a₁ S).card : ℝ)) ^ ((1 : ℝ) / 35),
    (((cls a₂ S).card : ℝ)) ^ ((1 : ℝ) / 35), p₀, rpow_card_nonneg _, ?_, ?_, ?_,
    fun p => le_sideSum S a₁ p, add_le_sideSum S hp₀⟩
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (ha₁' a₂)) (by norm_num)
  · rintro ⟨b, hb⟩
    have h1 : 1 ≤ (cls a₁ S).card := by
      have : (cls (b 0) S).Nonempty :=
        ⟨Fin.tail b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩, rfl⟩⟩
      exact le_trans (Finset.card_pos.2 this) (ha₁' (b 0))
    have h1' : (1 : ℝ) ≤ ((cls a₁ S).card : ℝ) := by exact_mod_cast h1
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 35) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one h1' (by norm_num)
  · rcases Finset.eq_empty_or_nonempty S with hSe | hS
    · have hz : ((S.card : ℝ)) ^ ((1 : ℝ) / 35) = 0 := by
        rw [hSe]
        simp only [Finset.card_empty, Nat.cast_zero]
        exact Real.zero_rpow (by norm_num)
      have h1 := rpow_card_nonneg (cls a₁ S)
      have h2 := rpow_card_nonneg (cls a₂ S)
      rw [hz]
      linarith
    · obtain ⟨b, hb⟩ := hS
      have h1 : 1 ≤ (cls a₁ S).card := by
        have : (cls (b 0) S).Nonempty :=
          ⟨Fin.tail b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩, rfl⟩⟩
        exact le_trans (Finset.card_pos.2 this) (ha₁' (b 0))
      have hmono : ((S.card : ℝ)) ^ ((1 : ℝ) / 35)
          ≤ (((cls a₁ S).card : ℝ) + 7 * ((cls a₂ S).card : ℝ)) ^ ((1 : ℝ) / 35) := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
        exact_mod_cast hcount
      refine le_trans hmono (rpow_add_seven_mul_le (Nat.cast_nonneg _) ?_ ?_)
      · exact_mod_cast ha₁' a₂
      · exact_mod_cast h1

end ProjShrink

end Hardness.HastadKhot
