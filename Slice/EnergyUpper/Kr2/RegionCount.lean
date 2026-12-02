import Slice.EnergyUpper.Kr2.OffDiagonalMoments

/-!
# Region counts

The count `regionCount` of positions in a range satisfying two threshold conditions, the count
of elements of a set whose position lies in a given range (`pos_range_count_bij`), and
`all_fiberT_zero_of_sumT_zero`: if the thresholds sum to zero, each threshold is zero.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The number of positions `p ∈ [lower, upper)` with `p - offset₁ < T₁` and `p - offset₂ < T₂`
(truncated subtraction on `ℕ`). This is the shape of the region counts `R1`, `R2`, `R3` in the
piecewise formula for `innerCount`.
-/
def _root_.Slice.UniqueTester.regionCount (T₁ T₂ lower upper offset₁ offset₂ : ℕ) : ℕ :=
  (Finset.range (upper - lower)).card.min
    ((Finset.range (upper - lower)).filter (fun j =>
      lower + j < upper ∧
      lower + j - offset₁ < T₁ ∧
      lower + j - offset₂ < T₂)).card

/-- On natural numbers, `f i < hi` is equivalent to `f i ≤ hi - 1` when `0 < hi`, so the two
filters agree. -/
lemma _root_.Slice.UniqueTester.filter_lt_eq_filter_le_sub_one {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (lo hi : ℕ) (h : 0 < hi) :
    s.filter (fun i => lo < f i ∧ f i < hi) =
    s.filter (fun i => lo < f i ∧ f i ≤ hi - 1) := by
  ext i
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨hi_mem, hgt, hlt⟩
    exact ⟨hi_mem, hgt, by omega⟩
  · intro ⟨hi_mem, hgt, hle⟩
    exact ⟨hi_mem, hgt, by omega⟩

/-- Let `pos` be at least `1` on `compK` and take each value `1, …, N + 1` at exactly one element of
`compK`. Then for `j < k ≤ N + 1`, exactly `k - j` elements `i ∈ compK` satisfy
`j < pos i ≤ k`.
-/
lemma _root_.Slice.UniqueTester.pos_range_count_bij {n : ℕ} (compK : Finset (Fin n)) (N : ℕ)
    (pos : Fin n → ℕ)
    (hpos_lower : ∀ i ∈ compK, 1 ≤ pos i)
    (pos_bij : ∀ k, 1 ≤ k → k ≤ N + 1 → ∃! i, i ∈ compK ∧ pos i = k) :
    ∀ j k : ℕ, j < k → k ≤ N + 1 →
    (compK.filter (fun i => j < pos i ∧ pos i ≤ k)).card = k - j := by
  intro j k hjk hk
  let target := Finset.range (k + 1) \ Finset.range (j + 1)
  have h_target_card : target.card = k - j := by
    have h_subset : Finset.range (j + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.le_of_lt (Nat.succ_lt_succ hjk))
    rw [Finset.card_sdiff_of_subset h_subset]
    simp only [Finset.card_range]
    omega
  suffices h : (compK.filter (fun i => j < pos i ∧ pos i ≤ k)).card = target.card by
    rw [h, h_target_card]
  apply Finset.card_bij (fun i _ => pos i)
  · intro i hi
    simp only [Finset.mem_filter, target, Finset.mem_sdiff, Finset.mem_range] at hi ⊢
    omega
  · intro a ha b hb hpos_eq
    simp only [Finset.mem_filter] at ha hb
    obtain ⟨ha_mem, ha_cond⟩ := ha
    obtain ⟨hb_mem, hb_cond⟩ := hb
    have ha_lo := hpos_lower a ha_mem
    have ha_hi : pos a ≤ N + 1 := by omega
    have hbij := pos_bij (pos a) ha_lo ha_hi
    obtain ⟨w, ⟨hw_mem, hw_pos⟩, h_unique⟩ := hbij
    have ha_sat : a ∈ compK ∧ pos a = pos a := ⟨ha_mem, rfl⟩
    have hb_sat : b ∈ compK ∧ pos b = pos a := ⟨hb_mem, hpos_eq.symm⟩
    calc a = w := h_unique a ha_sat
      _ = b := (h_unique b hb_sat).symm
  · intro m hm
    simp only [target, Finset.mem_sdiff, Finset.mem_range] at hm
    have hm_lo : 1 ≤ m := by omega
    have hm_hi : m ≤ N + 1 := Nat.le_trans (by omega : m ≤ k) hk
    obtain ⟨i, ⟨hi_compK, hi_pos⟩, _⟩ := pos_bij m hm_lo hm_hi
    refine ⟨i, ?_, hi_pos⟩
    rw [Finset.mem_filter]
    refine ⟨hi_compK, ?_⟩
    rw [hi_pos]; omega

/-- When `sumT = 0`, every fiber threshold is zero, since the thresholds are nonnegative.
-/
lemma _root_.Slice.UniqueTester.all_fiberT_zero_of_sumT_zero {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r))
    (h_sumT_zero : sumT hr U = 0) :
    ∀ F : Slice n (r - 1), fiberT hr U F = 0 := by
  have h_nonneg : ∀ F : Slice n (r - 1), 0 ≤ fiberT hr U F := fun F => by
    unfold fiberT; exact Nat.cast_nonneg _
  unfold sumT at h_sumT_zero
  exact fun F => Finset.sum_eq_zero_iff_of_nonneg (fun G _ => h_nonneg G) |>.mp h_sumT_zero F (Finset.mem_univ F)

end
end Slice
