import Slice.Agreement.MixedUG.CoordinateChoice
import Probability.Average.Fubini

/-!
# Averaging over the fibers of a map

If `f` is averaged over each fiber of a map `k` on a finite type, some nonempty fiber has average
at least the global average of `f` (`exists_fiber_finsetAvg_ge_avg`). The Barak–Kothari–Steurer
(BKS) expansion-to-soundness proof uses this to choose a label fiber whose internal retention is
at least the acceptance probability of the unique shortcode test.
-/

noncomputable section

namespace UniqueGames.BKS

/-- The uniform average of `f` over a finite set `S`; it is `0` when `S` is empty, since
`x / 0 = 0` in `ℝ`. -/
def finsetAvg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / S.card

/-- A fiber of a map from a finite domain. -/
def fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (k : α → β) (y : β) : Finset α :=
  Finset.univ.filter fun x => k x = y

/-- Summing, over a fiber of `k`, the average of `f` on that fiber gives the sum of `f` over it. -/
theorem sum_fiber_finsetAvg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (k : α → β) (f : α → ℝ) (y : β) :
    (∑ x ∈ fiber k y, finsetAvg (fiber k (k x)) f) =
      ∑ x ∈ fiber k y, f x := by
  classical
  by_cases hS : (fiber k y).Nonempty
  · have hkey : ∀ x ∈ fiber k y, fiber k (k x) = fiber k y := by
      intro x hx
      have hk : k x = y := (Finset.mem_filter.1 hx).2
      rw [hk]
    calc
      (∑ x ∈ fiber k y, finsetAvg (fiber k (k x)) f) =
          ∑ _x ∈ fiber k y, finsetAvg (fiber k y) f := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hkey x hx]
      _ = ∑ x ∈ fiber k y, f x := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold finsetAvg
        have hcard : ((fiber k y).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_ne_zero.mpr hS)
        field_simp [hcard]
  · have hEmpty : fiber k y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hEmpty]

/-- Repeating each fiber average at every point of that fiber preserves the
global average. -/
theorem avg_finsetAvg_fiber_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty α] (k : α → β) (f : α → ℝ) :
    Probability.avg (fun x : α => finsetAvg (fiber k (k x)) f) = Probability.avg f := by
  unfold Probability.avg
  congr 1
  calc
    ∑ x : α, finsetAvg (fiber k (k x)) f =
        ∑ y : β, ∑ x ∈ fiber k y, finsetAvg (fiber k (k x)) f := by
      symm
      exact Finset.sum_fiberwise Finset.univ k _
    _ = ∑ y : β, ∑ x ∈ fiber k y, f x := by
      apply Finset.sum_congr rfl
      intro y _
      exact sum_fiber_finsetAvg k f y
    _ = ∑ x : α, f x := Finset.sum_fiberwise Finset.univ k f

/-- Some nonempty fiber has conditional average at least the global average. -/
theorem exists_fiber_finsetAvg_ge_avg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] (k : α → β) (f : α → ℝ) :
    ∃ y : β, (fiber k y).Nonempty ∧ Probability.avg f ≤ finsetAvg (fiber k y) f := by
  obtain ⟨x, hx⟩ := Probability.exists_ge_avg
    (fun x : α => finsetAvg (fiber k (k x)) f)
  refine ⟨k x, ?_, ?_⟩
  · exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · rw [avg_finsetAvg_fiber_comp] at hx
    exact hx

end UniqueGames.BKS
